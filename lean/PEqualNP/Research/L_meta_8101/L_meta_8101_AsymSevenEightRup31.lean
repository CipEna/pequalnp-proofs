import PEqualNP.Research.L_meta_8101.L_meta_8101_AsymSevenEightRup30

namespace Cached8101.AsymSevenEight

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d15106 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b444 : ¬ v 444 := u6x0 (d15094 v h) (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b25 : v 25 := u6x0 (d15065 v h) (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b25) (neg2 b29)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b508 : ¬ v 508 := u7x0 (d15101 v h) (neg2 b21) (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b81 : v 81 := u7x0 (d15105 v h) (neg2 b21) (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b411 : ¬ v 411 := u2x0 h.g24.c2163 (neg2 b81)
  have b612 : ¬ v 612 := u2x0 h.g39.c3436 (neg2 b81)
  have b379 : v 379 := u2x0 h.g29.c2532 (neg2 b81)
  have b373 : v 373 := u8x3 (d15040 v h) (neg2 b81) b328 b280 (neg2 b62) b33 b138 (neg2 b69)
  have b34 : v 34 := u10x4 (d14012 v h) (neg2 b102) (neg2 b379) b508 b612 b37 b10 b411 b507 b60
  have b7 : v 7 := u3x2 h.g23.c2051 (neg2 b373) (neg2 b62)
  exact u4x4 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b34) (neg2 b36)

theorem d15107 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 4 ∨ v 373 ∨ v 544 ∨ ¬ v 508 ∨ v 444 ∨ ¬ v 476 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b377 : ¬ v 377 := u8x1 (d14960 v h) b6 b4 b444 b544 (neg2 b85) b18 b60
  have b411 : v 411 := u8x1 (d14573 v h) b4 b18 b544 b444 (neg2 b85) b6 b60
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b375 : ¬ v 375 := u4x2 h.g40.c3561 (neg2 b69) (neg2 b137) (neg2 b411)
  have b374 : ¬ v 374 := u4x2 h.g40.c3560 (neg2 b69) (neg2 b137) (neg2 b411)
  exact u7x7 (d14473 v h) (neg2 b508) b374 b375 (neg2 b411) b373 (neg2 b476) (neg2 b61)

theorem d15108 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ v 218 ∨ ¬ v 6 ∨ v 4 ∨ ¬ v 508 ∨ v 21 ∨ v 444 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 257 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b257 : ¬ v 257 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b259 : v 259 := u6x2 (d9888 v h) b81 (neg2 b73) b21 b257 b258
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b19 : v 19 := u6x0 (d14728 v h) b411 b444 b576 b18 (neg2 b69)
  have b8 : ¬ v 8 := u12x1 (d15035 v h) (neg2 b508) b444 (neg2 b36) b4 b21 b607 (neg2 b20) (neg2 b476) b257 b18 (neg2 b69)
  have b16 : ¬ v 16 := u4x1 h.g2.c186 (neg2 b6) (neg2 b19) (neg2 b24)
  have b219 : v 219 := u6x3 (d9860 v h) b80 (neg2 b72) b218 b8 b217
  exact u2x2 h.g12.c1083 (neg2 b219) b16

theorem d15109 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 508 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b444 : ¬ v 444 := u6x0 (d15094 v h) (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b21 : ¬ v 21 := u6x0 (d15106 v h) (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b259 : v 259 := u6x2 (d9888 v h) b81 (neg2 b73) b21 b257 b258
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b40 : ¬ v 40 := u4x3 h.g4.c358 (neg2 b20) (neg2 b24) (neg2 b36)
  have b66 : ¬ v 66 := u3x1 h.g29.c2559 (neg2 b508) b40
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b59 : ¬ v 59 := u3x1 h.g29.c2553 (neg2 b508) b33
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b25 : v 25 := u6x0 (d15065 v h) (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b25) (neg2 b29)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b6 : v 6 := u9x0 (d15107 v h) b4 b373 b544 (neg2 b508) b444 (neg2 b476) b18 (neg2 b69)
  have b27 : ¬ v 27 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b25)
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b61 : ¬ v 61 := u3x1 h.g27.c2429 (neg2 b476) b27
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b58 : ¬ v 58 := u12x0 (d15108 v h) b218 (neg2 b6) b4 (neg2 b508) b21 b444 (neg2 b20) (neg2 b476) b257 b18 (neg2 b69)
  have b607 : ¬ v 607 := u3x0 h.g38.c3389 (neg2 b377) b27
  have b8 : ¬ v 8 := u12x1 (d15035 v h) (neg2 b508) b444 (neg2 b36) b4 b21 b607 (neg2 b20) (neg2 b476) b257 b18 (neg2 b69)
  have b7 : v 7 := u15x0 (d15013 v h) b58 (neg2 b24) (neg2 b508) b576 b444 b8 b10 (neg2 b36) b124 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  exact u15x15 (d15014 v h) (neg2 b7) (neg2 b382) (neg2 b24) b576 b444 b8 b149 (neg2 b36) b4 (neg2 b102) b373 (neg2 b20) (neg2 b476) b18 (neg2 b69)

theorem d15110 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b444 : ¬ v 444 := u6x0 (d15094 v h) (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b21 : ¬ v 21 := u6x0 (d15106 v h) (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b25 : v 25 := u6x0 (d15065 v h) (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b25) (neg2 b29)
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b259 : v 259 := u6x2 (d9888 v h) b81 (neg2 b73) b21 b257 b258
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b4 : v 4 := u7x0 (d15109 v h) (neg2 b508) (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b58 : ¬ v 58 := u8x1 (d14220 v h) b1 b328 b280 b279 b327 (neg2 b62) (neg2 b84)
  have b7 : v 7 := u13x0 (d15048 v h) b208 (neg2 b36) b10 b58 (neg2 b4) b81 b124 (neg2 b20) (neg2 b476) b33 b138 (neg2 b69)
  have b78 : v 78 := u13x0 (d15050 v h) (neg2 b7) (neg2 b36) b149 b58 (neg2 b4) (neg2 b102) (neg2 b20) (neg2 b62) b33 (neg2 b2) b18 (neg2 b173)
  have b411 : ¬ v 411 := u2x0 h.g24.c2160 (neg2 b78)
  have b19 : v 19 := u6x0 (d14728 v h) b411 b444 b576 b18 (neg2 b69)
  have b35 : ¬ v 35 := u4x2 h.g4.c350 (neg2 b19) (neg2 b20) (neg2 b36)
  have b5 : ¬ v 5 := u4x0 h.g0.c42 (neg2 b7) (neg2 b19) (neg2 b20)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b6 : ¬ v 6 := u4x0 h.g2.c186 (neg2 b16) (neg2 b19) (neg2 b24)
  have b22 : ¬ v 22 := u4x1 h.g4.c356 (neg2 b20) (neg2 b36) (neg2 b38)
  have b147 : v 147 := u9x0 (d14574 v h) (neg2 b4) b5 b149 b18 b100 (neg2 b62) b6 (neg2 b69)
  exact u2x2 h.g9.c801 (neg2 b147) b22

theorem d15111 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b25 : v 25 := u6x0 (d15065 v h) (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b444 : ¬ v 444 := u6x0 (d15094 v h) (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b352 : ¬ v 352 := u3x0 (d13653 v h) b208 (neg2 b69)
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b25) (neg2 b29)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b304 : ¬ v 304 := u7x0 (d12715 v h) b207 (neg2 b36) b208 (neg2 b102) b242 (neg2 b69)
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b21 : ¬ v 21 := u6x0 (d15106 v h) (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b508 : ¬ v 508 := u6x0 (d15110 v h) (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b63 : ¬ v 63 := u9x0 (d14881 v h) b351 b303 b304 b10 b508 b352 b507 (neg2 b85)
  have b78 : ¬ v 78 := u10x0 (d15049 v h) b508 b304 b352 b10 b351 b303 (neg2 b62) b507 (neg2 b85)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  have b576 : v 576 := u8x1 (d15055 v h) b10 b508 (neg2 b379) b21 b507 b18 (neg2 b69)
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b79 : ¬ v 79 := u2x1 h.g35.c3057 (neg2 b576)
  have b59 : ¬ v 59 := u3x1 h.g35.c3058 (neg2 b576) b17
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b31 : v 31 := u3x2 h.g28.c2432 (neg2 b476) (neg2 b65)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  have b14 : ¬ v 14 := u4x1 h.g2.c202 (neg2 b3) (neg2 b25) (neg2 b31)
  have b81 : ¬ v 81 := u8x0 (d15040 v h) b328 b280 b373 (neg2 b62) b33 b138 (neg2 b69)
  have b183 : ¬ v 183 := u2x0 h.g11.c942 b14
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b6 : v 6 := u6x5 (d9836 v h) b79 (neg2 b72) b184 b183 b182
  have b4 : v 4 := u12x4 (d15041 v h) b10 (neg2 b379) b253 b508 b81 b21 (neg2 b20) (neg2 b62) b33 (neg2 b85) (neg2 b69)
  have b5 : ¬ v 5 := u4x1 h.g0.c8 (neg2 b2) (neg2 b4) (neg2 b6)
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b58 : ¬ v 58 := u8x1 (d14220 v h) b1 b328 b280 b279 b327 (neg2 b62) (neg2 b84)
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  exact u6x6 (d9796 v h) b58 (neg2 b75) b124 b33 b123 b122

theorem d15112 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 382 ∨ ¬ v 24 ∨ ¬ v 5 ∨ ¬ v 6 ∨ v 444 ∨ v 576 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b16 : ¬ v 16 := u4x3 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6)
  have b19 : ¬ v 19 := u4x2 h.g0.c46 (neg2 b5) (neg2 b15) (neg2 b24)
  have b411 : ¬ v 411 := u3x0 h.g24.c2172 (neg2 b382) b16
  exact u6x6 (d14728 v h) b19 b411 b444 b576 b18 (neg2 b69)

theorem d15113 (v : Nat → Prop) (h : Inputs v) : v 25 ∨ v 58 ∨ ¬ v 6 ∨ v 4 ∨ v 373 ∨ v 81 ∨ v 149 ∨ ¬ v 21 ∨ v 20 ∨ ¬ v 476 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : ¬ v 25 := fun z => rejected (Or.inl z)
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b118 : v 118 := u12x1 (d14954 v h) b58 b4 b149 (neg2 b29) (neg2 b101) b243 (neg2 b21) b25 (neg2 b62) b18 (neg2 b69)
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b91 : v 91 := u2x1 h.g7.c678 (neg2 b118)
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b248 : ¬ v 248 := u2x0 h.g13.c1203 (neg2 b91)
  have b5 : v 5 := u3x2 h.g10.c906 (neg2 b173) (neg2 b91)
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b32 : ¬ v 32 := u4x3 h.g4.c333 (neg2 b21) (neg2 b24) (neg2 b29)
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b15 : ¬ v 15 := u9x0 (d15112 v h) (neg2 b382) (neg2 b24) (neg2 b5) (neg2 b6) b444 b576 b18 (neg2 b69)
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b9 : v 9 := u6x4 (d9880 v h) b81 (neg2 b57) b248 b249 b247
  have b19 : ¬ v 19 := u4x2 h.g0.c43 (neg2 b5) (neg2 b9) (neg2 b21)
  have b411 : v 411 := u6x1 (d14728 v h) b19 b444 b576 b18 (neg2 b69)
  have b375 : ¬ v 375 := u4x2 h.g40.c3561 (neg2 b69) (neg2 b137) (neg2 b411)
  have b374 : ¬ v 374 := u4x2 h.g40.c3560 (neg2 b69) (neg2 b137) (neg2 b411)
  exact u5x5 (d10308 v h) b15 (neg2 b382) b374 b375 b373

theorem d15114 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ ¬ v 22 ∨ ¬ v 38 ∨ v 612 ∨ ¬ v 102 ∨ v 444 ∨ v 576 ∨ v 33 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b445 : ¬ v 445 := u3x0 h.g26.c2309 (neg2 b275) b17
  have b19 : v 19 := u6x4 (d12004 v h) (neg2 b275) b576 b444 b17 (neg2 b93)
  have b614 : v 614 := u5x2 (d10274 v h) (neg2 b275) b33 b612 (neg2 b102)
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b35 : ¬ v 35 := u4x2 h.g4.c352 (neg2 b19) (neg2 b22) (neg2 b38)
  exact u3x3 h.g39.c3455 (neg2 b614) (neg2 b335) b35

theorem d15115 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 1 ∨ v 389 ∨ v 540 ∨ ¬ v 377 ∨ v 59 ∨ v 444 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inl z))
  have b389 : ¬ v 389 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b323 : ¬ v 323 := u7x0 (d12609 v h) b444 b1 b5 b17 b540 (neg2 b84)
  have b390 : v 390 := u5x2 (d9716 v h) b59 (neg2 b377) b5 b389
  exact u2x2 h.g23.c2090 (neg2 b390) b323

theorem d15116 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 7 ∨ v 94 ∨ v 27 ∨ ¬ v 6 ∨ v 10 ∨ ¬ v 476 ∨ ¬ v 3 ∨ v 217 ∨ ¬ v 2 ∨ v 212 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b8 : ¬ v 8 := u6x2 (d6855 v h) b10 b27 (neg2 b5) (neg2 b3) (neg2 b2)
  exact u10x10 (d13592 v h) b94 b8 b7 (neg2 b72) (neg2 b57) b80 b217 (neg2 b6) (neg2 b5) b212

theorem d15117 (v : Nat → Prop) (h : Inputs v) : ¬ v 323 ∨ ¬ v 22 ∨ ¬ v 38 ∨ v 612 ∨ ¬ v 102 ∨ v 444 ∨ v 576 ∨ v 33 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b445 : v 445 := u4x2 (d10440 v h) b17 (neg2 b323) b444
  have b19 : v 19 := u7x5 (d12003 v h) (neg2 b323) b576 b444 b17 b575 (neg2 b93)
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b35 : ¬ v 35 := u4x2 h.g4.c352 (neg2 b19) (neg2 b22) (neg2 b38)
  exact u5x5 (d10273 v h) b35 (neg2 b287) b614 b612 (neg2 b102)

theorem d15118 (v : Nat → Prop) (h : Inputs v) : v 9 ∨ v 27 ∨ v 58 ∨ ¬ v 6 ∨ ¬ v 508 ∨ v 10 ∨ ¬ v 21 ∨ ¬ v 29 ∨ v 243 ∨ ¬ v 36 ∨ v 444 ∨ v 576 ∨ ¬ v 476 ∨ v 33 ∨ v 138 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : ¬ v 9 := fun z => rejected (Or.inl z)
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b61 : ¬ v 61 := u3x1 h.g27.c2429 (neg2 b476) b27
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b59 : ¬ v 59 := u3x1 h.g29.c2553 (neg2 b508) b33
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b612 : ¬ v 612 := u3x0 (d13544 v h) (neg2 b508) (neg2 b476)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b98 : ¬ v 98 := u5x0 (d10004 v h) b9 b243 b242 b241
  have b123 : ¬ v 123 := u8x0 (d15097 v h) (neg2 b6) b9 b81 b10 (neg2 b62) b252 (neg2 b69)
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b30 : ¬ v 30 := u4x3 h.g4.c331 (neg2 b21) (neg2 b22) (neg2 b29)
  have b64 : ¬ v 64 := u3x1 h.g28.c2431 (neg2 b476) b30
  have b380 : v 380 := u2x0 h.g30.c2653 b64
  have b275 : ¬ v 275 := u9x0 (d15114 v h) (neg2 b22) (neg2 b38) b612 (neg2 b102) b444 b576 b33 (neg2 b69)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b401 : ¬ v 401 := u2x0 h.g24.c2120 b275
  have b323 : ¬ v 323 := u9x0 (d15117 v h) (neg2 b22) (neg2 b38) b612 (neg2 b102) b444 b576 b33 (neg2 b69)
  have b402 : ¬ v 402 := u2x0 h.g24.c2123 b323
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b11 : v 11 := u5x2 (d9722 v h) b59 (neg2 b380) b401 b402
  have b5 : v 5 := u5x0 (d10304 v h) (neg2 b377) b374 b375 b373
  have b7 : ¬ v 7 := u4x0 h.g1.c104 (neg2 b11) (neg2 b36) (neg2 b38)
  have b8 : ¬ v 8 := u6x2 (d6855 v h) b10 b27 (neg2 b5) (neg2 b3) (neg2 b2)
  exact u10x10 (d13592 v h) b94 b8 b7 (neg2 b72) (neg2 b57) b80 b217 (neg2 b6) (neg2 b5) b212

theorem d15119 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ ¬ v 6 ∨ v 4 ∨ v 81 ∨ v 10 ∨ ¬ v 21 ∨ v 20 ∨ ¬ v 476 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b330 : ¬ v 330 := u2x0 h.g19.c1710 (neg2 b62)
  have b282 : ¬ v 282 := u2x0 h.g15.c1338 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b78 : ¬ v 78 := u9x1 (d14246 v h) (neg2 b101) b26 b4 (neg2 b85) b333 b285 b330 b282
  have b153 : v 153 := u10x7 (d13384 v h) b99 b78 b18 b26 (neg2 b21) b148 (neg2 b29) (neg2 b74) (neg2 b73)
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  have b92 : v 92 := u2x1 h.g9.c816 (neg2 b153)
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b30 : ¬ v 30 := u4x3 h.g4.c331 (neg2 b21) (neg2 b22) (neg2 b29)
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b64 : ¬ v 64 := u3x1 h.g28.c2431 (neg2 b476) b30
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b380 : v 380 := u2x0 h.g30.c2653 b64
  have b19 : ¬ v 19 := u4x2 h.g2.c186 (neg2 b6) (neg2 b16) (neg2 b24)
  have b12 : ¬ v 12 := u4x0 h.g2.c195 (neg2 b16) (neg2 b22) (neg2 b24)
  have b411 : v 411 := u6x1 (d14728 v h) b19 b444 b576 b18 (neg2 b69)
  exact u3x3 h.g24.c2170 (neg2 b411) (neg2 b380) b12

theorem d15120 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 4 ∨ ¬ v 508 ∨ v 10 ∨ ¬ v 21 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : ¬ v 58 := fun z => rejected (Or.inl z)
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : ¬ v 20 := u5x0 (d15111 v h) (neg2 b476) b33 b18 (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b544 : ¬ v 544 := u7x0 (d14994 v h) b149 (neg2 b29) (neg2 b21) (neg2 b476) b18 b148
  have b59 : ¬ v 59 := u3x1 h.g29.c2553 (neg2 b508) b33
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b6 : v 6 := u9x0 (d15107 v h) b4 b373 b544 (neg2 b508) b444 (neg2 b476) b18 (neg2 b69)
  have b26 : v 26 := u10x0 (d15119 v h) (neg2 b6) b4 b81 b10 (neg2 b21) b20 (neg2 b476) b18 (neg2 b69)
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b25 : v 25 := u12x0 (d15113 v h) b58 (neg2 b6) b4 b373 b81 b149 (neg2 b21) b20 (neg2 b476) b18 (neg2 b69)
  have b27 : v 27 := u16x1 (d15118 v h) b9 b58 (neg2 b6) (neg2 b508) b10 (neg2 b21) (neg2 b29) b243 (neg2 b36) b444 b576 (neg2 b476) b33 b138 (neg2 b69)
  exact u4x4 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b25) (neg2 b27)

theorem d15121 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 508 ∨ v 10 ∨ ¬ v 21 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b59 : ¬ v 59 := u3x1 h.g29.c2553 (neg2 b508) b33
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b20 : ¬ v 20 := u5x0 (d15111 v h) (neg2 b476) b33 b18 (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b544 : ¬ v 544 := u7x0 (d14994 v h) b149 (neg2 b29) (neg2 b21) (neg2 b476) b18 b148
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b6 : v 6 := u9x0 (d15107 v h) b4 b373 b544 (neg2 b508) b444 (neg2 b476) b18 (neg2 b69)
  have b26 : v 26 := u10x0 (d15119 v h) (neg2 b6) b4 b81 b10 (neg2 b21) b20 (neg2 b476) b18 (neg2 b69)
  have b58 : v 58 := u9x0 (d15120 v h) b4 (neg2 b508) b10 (neg2 b21) (neg2 b476) b33 b18 (neg2 b69)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b1 : v 1 := u8x0 (d14220 v h) (neg2 b58) b328 b280 b279 b327 (neg2 b62) (neg2 b84)
  have b19 : v 19 := u6x0 (d14728 v h) b411 b444 b576 b18 (neg2 b69)
  have b25 : ¬ v 25 := u4x2 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b26)
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b178 : v 178 := u6x5 (d9833 v h) (neg2 b58) (neg2 b57) b179 b177 b5
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b14 : ¬ v 14 := u4x3 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3)
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b16 : ¬ v 16 := u4x1 h.g2.c186 (neg2 b6) (neg2 b19) (neg2 b24)
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  exact u2x2 h.g14.c1221 (neg2 b254) b16

theorem d15122 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ v 9 ∨ ¬ v 382 ∨ ¬ v 24 ∨ ¬ v 4 ∨ v 81 ∨ v 444 ∨ v 576 ∨ ¬ v 57 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inl z))
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b248 : ¬ v 248 := u2x0 h.g13.c1203 (neg2 b91)
  have b5 : v 5 := u3x2 h.g10.c906 (neg2 b173) (neg2 b91)
  have b249 : v 249 := u6x3 (d9880 v h) b81 (neg2 b57) b248 b9 b247
  have b15 : v 15 := u2x1 h.g13.c1207 (neg2 b249)
  have b16 : ¬ v 16 := u4x3 h.g0.c13 (neg2 b2) (neg2 b15) (neg2 b4)
  have b19 : ¬ v 19 := u4x2 h.g0.c46 (neg2 b5) (neg2 b15) (neg2 b24)
  have b411 : ¬ v 411 := u3x0 h.g24.c2172 (neg2 b382) b16
  exact u6x6 (d14728 v h) b19 b411 b444 b576 b18 (neg2 b69)

theorem d15123 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 6 ∨ v 10 ∨ ¬ v 21 ∨ v 444 ∨ v 576 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b411 : ¬ v 411 := u2x0 h.g24.c2160 (neg2 b78)
  have b19 : ¬ v 19 := u8x7 (d9527 v h) (neg2 b78) b6 (neg2 b21) b10 b60 b444 b18
  exact u6x6 (d14728 v h) b19 b411 b444 b576 b18 (neg2 b69)

theorem d15124 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 382 ∨ ¬ v 24 ∨ v 58 ∨ ¬ v 4 ∨ v 81 ∨ ¬ v 21 ∨ ¬ v 29 ∨ v 243 ∨ v 444 ∨ v 576 ∨ ¬ v 62 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b25 : ¬ v 25 := u4x2 h.g2.c197 (neg2 b3) (neg2 b4) (neg2 b26)
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b98 : ¬ v 98 := u5x0 (d10004 v h) b9 b243 b242 b241
  have b91 : ¬ v 91 := u11x0 (d15122 v h) b9 (neg2 b382) (neg2 b24) (neg2 b4) b81 b444 b576 (neg2 b57) b18 (neg2 b69)
  have b118 : v 118 := u8x3 (d14973 v h) b98 b58 (neg2 b29) (neg2 b21) b25 (neg2 b62) (neg2 b69)
  exact u2x2 h.g7.c678 (neg2 b118) b91

theorem d15125 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 26 ∨ v 99 ∨ v 10 ∨ ¬ v 21 ∨ ¬ v 29 ∨ v 444 ∨ v 576 ∨ ¬ v 74 ∨ ¬ v 73 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b99 : ¬ v 99 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b78 : ¬ v 78 := u8x0 (d15123 v h) b6 b10 (neg2 b21) b444 b576 b18 (neg2 b69)
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  exact u10x10 (d13384 v h) b99 b78 b18 b26 (neg2 b21) b148 (neg2 b29) b153 (neg2 b74) (neg2 b73)

theorem d15126 (v : Nat → Prop) (h : Inputs v) : v 25 ∨ v 5 ∨ v 58 ∨ v 149 ∨ ¬ v 21 ∨ v 119 ∨ ¬ v 29 ∨ v 243 ∨ v 189 ∨ v 179 ∨ v 444 ∨ v 576 ∨ ¬ v 62 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : ¬ v 25 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b98 : v 98 := u8x0 (d14973 v h) b58 (neg2 b29) b118 (neg2 b21) b25 (neg2 b62) (neg2 b69)
  have b117 : v 117 := u6x3 (d9793 v h) b58 (neg2 b74) b119 b25 b118
  have b9 : v 9 := u5x1 (d10004 v h) (neg2 b98) b243 b242 b241
  have b30 : v 30 := u2x1 h.g7.c677 (neg2 b117)
  have b22 : ¬ v 22 := u4x1 h.g4.c331 (neg2 b21) (neg2 b29) (neg2 b30)
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b79 : ¬ v 79 := u6x0 (d9813 v h) (neg2 b73) b149 b147 b148 b18
  have b78 : v 78 := u6x0 (d9812 v h) (neg2 b73) b149 b147 b148 b18
  have b178 : v 178 := u6x5 (d9832 v h) b79 (neg2 b57) b179 b177 b5
  have b411 : ¬ v 411 := u2x0 h.g24.c2160 (neg2 b78)
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b19 : v 19 := u6x0 (d14728 v h) b411 b444 b576 b18 (neg2 b69)
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b27 : ¬ v 27 := u4x2 h.g3.c323 (neg2 b19) (neg2 b21) (neg2 b29)
  have b188 : ¬ v 188 := u2x0 h.g11.c956 b31
  exact u6x6 (d9841 v h) b79 (neg2 b74) b189 b188 b187 b27

theorem d15127 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 10 ∨ ¬ v 21 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : ¬ v 20 := u5x0 (d15111 v h) (neg2 b476) b33 b18 (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b59 : ¬ v 59 := u3x1 h.g29.c2553 (neg2 b508) b33
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b4 : v 4 := u8x0 (d15121 v h) (neg2 b508) b10 (neg2 b21) (neg2 b476) b33 b18 (neg2 b69)
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b87 : ¬ v 87 := u4x0 (d7132 v h) (neg2 b4) (neg2 b69) (neg2 b137)
  have b58 : ¬ v 58 := u8x1 (d14220 v h) b1 b328 b280 b279 b327 (neg2 b62) (neg2 b84)
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b32 : ¬ v 32 := u4x3 h.g4.c333 (neg2 b21) (neg2 b24) (neg2 b29)
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b26 : ¬ v 26 := u14x0 (d15124 v h) (neg2 b382) (neg2 b24) b58 (neg2 b4) b81 (neg2 b21) (neg2 b29) b243 b444 b576 (neg2 b62) b18 (neg2 b69)
  have b6 : v 6 := u12x0 (d15125 v h) b26 b99 b10 (neg2 b21) (neg2 b29) b444 b576 (neg2 b74) (neg2 b73) b18 (neg2 b69)
  have b5 : ¬ v 5 := u4x1 h.g0.c8 (neg2 b2) (neg2 b4) (neg2 b6)
  have b25 : v 25 := u15x0 (d15126 v h) b5 b58 b149 (neg2 b21) b119 (neg2 b29) b243 b189 b179 b444 b576 (neg2 b62) b18 (neg2 b69)
  have b27 : ¬ v 27 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b25)
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b61 : ¬ v 61 := u3x1 h.g27.c2429 (neg2 b476) b27
  have b9 : v 9 := u16x0 (d15118 v h) b27 b58 (neg2 b6) (neg2 b508) b10 (neg2 b21) (neg2 b29) b243 (neg2 b36) b444 b576 (neg2 b476) b33 b138 (neg2 b69)
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b15 : ¬ v 15 := u4x1 h.g0.c53 (neg2 b9) (neg2 b21) (neg2 b24)
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b7 : v 7 := u6x2 (d9856 v h) b80 (neg2 b57) b213 b212 b214
  have b8 : ¬ v 8 := u4x3 h.g0.c9 (neg2 b2) (neg2 b7) (neg2 b4)
  have b219 : v 219 := u6x3 (d9860 v h) b80 (neg2 b72) b218 b8 b217
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b19 : ¬ v 19 := u4x2 h.g2.c186 (neg2 b6) (neg2 b16) (neg2 b24)
  have b411 : v 411 := u6x1 (d14728 v h) b19 b444 b576 b18 (neg2 b69)
  have b375 : ¬ v 375 := u4x2 h.g40.c3561 (neg2 b69) (neg2 b137) (neg2 b411)
  have b374 : ¬ v 374 := u4x2 h.g40.c3560 (neg2 b69) (neg2 b137) (neg2 b411)
  exact u5x5 (d10304 v h) b5 (neg2 b377) b374 b375 b373

theorem d15128 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 4 ∨ v 99 ∨ v 10 ∨ ¬ v 21 ∨ v 328 ∨ v 280 ∨ ¬ v 29 ∨ v 184 ∨ v 179 ∨ v 444 ∨ v 576 ∨ ¬ v 476 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b99 : ¬ v 99 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b184 : ¬ v 184 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b544 : ¬ v 544 := u7x0 (d14994 v h) b149 (neg2 b29) (neg2 b21) (neg2 b476) b18 b148
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b324 : ¬ v 324 := u2x0 h.g19.c1665 (neg2 b62)
  have b276 : ¬ v 276 := u2x0 h.g14.c1293 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b377 : ¬ v 377 := u8x1 (d14960 v h) b6 b4 b444 b544 (neg2 b85) b18 b60
  have b411 : v 411 := u8x1 (d14573 v h) b4 b18 b544 b444 (neg2 b85) b6 b60
  have b78 : ¬ v 78 := u8x0 (d15123 v h) b6 b10 (neg2 b21) b444 b576 b18 (neg2 b69)
  have b26 : v 26 := u12x1 (d15125 v h) b6 b99 b10 (neg2 b21) (neg2 b29) b444 b576 (neg2 b74) (neg2 b73) b18 (neg2 b69)
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b82 : ¬ v 82 := u2x1 h.g26.c2281 b377
  have b79 : ¬ v 79 := u2x1 h.g26.c2278 b377
  have b83 : ¬ v 83 := u2x1 h.g26.c2282 b377
  have b59 : ¬ v 59 := u3x2 (d11995 v h) b377 b10
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b277 : ¬ v 277 := u2x0 h.g15.c1304 b82
  have b183 : v 183 := u6x3 (d9836 v h) b79 (neg2 b72) b184 b182 b6
  have b325 : ¬ v 325 := u2x0 h.g19.c1676 b83
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b275 : ¬ v 275 := u8x0 (d12104 v h) (neg2 b2) (neg2 b137) b279 (neg2 b69) b280 b276 b277
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b323 : ¬ v 323 := u7x0 (d12103 v h) (neg2 b137) b327 (neg2 b69) b328 b324 b325
  have b30 : ¬ v 30 := u4x3 h.g4.c331 (neg2 b21) (neg2 b22) (neg2 b29)
  have b178 : v 178 := u6x5 (d9832 v h) b79 (neg2 b57) b179 b177 b5
  have b401 : ¬ v 401 := u2x0 h.g24.c2120 b275
  have b402 : ¬ v 402 := u2x0 h.g24.c2123 b323
  have b64 : ¬ v 64 := u3x1 h.g28.c2431 (neg2 b476) b30
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b380 : v 380 := u2x0 h.g30.c2653 b64
  exact u7x7 (d13913 v h) (neg2 b380) (neg2 b14) (neg2 b13) (neg2 b411) b59 b402 b401

theorem d15129 (v : Nat → Prop) (h : Inputs v) : v 25 ∨ v 81 ∨ v 58 ∨ ¬ v 6 ∨ v 4 ∨ v 149 ∨ ¬ v 21 ∨ v 20 ∨ ¬ v 476 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : ¬ v 25 := fun z => rejected (Or.inl z)
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b373 : v 373 := u12x4 (d15113 v h) b25 b58 (neg2 b6) b4 b81 b149 (neg2 b21) b20 (neg2 b476) b18 (neg2 b69)
  exact u2x2 h.g23.c2047 (neg2 b373) b59

theorem d15130 (v : Nat → Prop) (h : Inputs v) : v 373 ∨ v 1 ∨ v 27 ∨ v 540 ∨ ¬ v 380 ∨ v 37 ∨ ¬ v 22 ∨ ¬ v 38 ∨ v 9 ∨ ¬ v 6 ∨ v 10 ∨ ¬ v 102 ∨ ¬ v 36 ∨ v 444 ∨ v 576 ∨ ¬ v 476 ∨ v 33 ∨ v 138 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b373 : ¬ v 373 := fun z => rejected (Or.inl z)
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b380 : v 380 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b61 : ¬ v 61 := u3x1 h.g27.c2429 (neg2 b476) b27
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b63 : v 63 := u7x0 (d13534 v h) b33 b9 b540 b373 b1 (neg2 b84)
  have b612 : ¬ v 612 := u3x0 h.g39.c3441 (neg2 b63) b37
  have b275 : ¬ v 275 := u9x0 (d15114 v h) (neg2 b22) (neg2 b38) b612 (neg2 b102) b444 b576 b33 (neg2 b69)
  have b323 : ¬ v 323 := u9x0 (d15117 v h) (neg2 b22) (neg2 b38) b612 (neg2 b102) b444 b576 b33 (neg2 b69)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b5 : v 5 := u5x0 (d10304 v h) (neg2 b377) b374 b375 b373
  have b11 : v 11 := u5x0 (d10303 v h) (neg2 b380) b374 b375 b373
  have b7 : v 7 := u11x1 (d15116 v h) (neg2 b5) b94 b27 (neg2 b6) b10 (neg2 b476) (neg2 b3) b217 (neg2 b2) b212
  exact u4x4 h.g1.c104 (neg2 b7) (neg2 b11) (neg2 b36) (neg2 b38)

theorem d15131 (v : Nat → Prop) (h : Inputs v) : v 81 ∨ v 58 ∨ v 4 ∨ v 10 ∨ ¬ v 21 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : ¬ v 81 := fun z => rejected (Or.inl z)
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b20 : ¬ v 20 := u5x0 (d15111 v h) (neg2 b476) b33 b18 (neg2 b69)
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b6 : v 6 := u15x0 (d15128 v h) b4 b99 b10 (neg2 b21) b328 b280 (neg2 b29) b184 b179 b444 b576 (neg2 b476) b18 (neg2 b69)
  have b508 : ¬ v 508 := u7x0 (d15127 v h) b10 (neg2 b21) (neg2 b476) b33 b18 (neg2 b69)
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b26 : v 26 := u10x0 (d15119 v h) (neg2 b6) b4 b81 b10 (neg2 b21) b20 (neg2 b476) b18 (neg2 b69)
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b98 : ¬ v 98 := u5x0 (d10004 v h) b9 b243 b242 b241
  have b123 : ¬ v 123 := u8x0 (d15097 v h) (neg2 b6) b9 b81 b10 (neg2 b62) b252 (neg2 b69)
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b37 : ¬ v 37 := u4x2 h.g4.c359 (neg2 b21) (neg2 b22) (neg2 b38)
  have b30 : ¬ v 30 := u4x3 h.g4.c331 (neg2 b21) (neg2 b22) (neg2 b29)
  have b64 : ¬ v 64 := u3x1 h.g28.c2431 (neg2 b476) b30
  have b380 : v 380 := u2x0 h.g30.c2653 b64
  have b540 : ¬ v 540 := u2x0 h.g31.c2677 b64
  have b25 : v 25 := u11x0 (d15129 v h) b81 b58 (neg2 b6) b4 b149 (neg2 b21) b20 (neg2 b476) b18 (neg2 b69)
  have b27 : ¬ v 27 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b25)
  have b1 : ¬ v 1 := u4x0 h.g0.c57 (neg2 b2) (neg2 b25) (neg2 b26)
  have b373 : v 373 := u19x0 (d15130 v h) b1 b27 b540 (neg2 b380) b37 (neg2 b22) (neg2 b38) b9 (neg2 b6) b10 (neg2 b102) (neg2 b36) b444 b576 (neg2 b476) b33 b138 (neg2 b69)
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b411 : ¬ v 411 := u4x3 h.g40.c3559 (neg2 b69) (neg2 b137) (neg2 b373)
  have b7 : v 7 := u3x2 h.g23.c2051 (neg2 b373) (neg2 b62)
  have b63 : ¬ v 63 := u3x1 h.g23.c2052 (neg2 b373) b9
  have b612 : ¬ v 612 := u3x0 h.g39.c3437 (neg2 b59) b33
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  exact u10x10 (d14012 v h) (neg2 b102) (neg2 b379) b508 b612 b34 b37 b10 b411 b507 b60

theorem d15132 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ v 4 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : ¬ v 20 := u5x0 (d15111 v h) (neg2 b476) b33 b18 (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b330 : ¬ v 330 := u2x0 h.g19.c1710 (neg2 b62)
  have b282 : ¬ v 282 := u2x0 h.g15.c1338 (neg2 b62)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b411 : ¬ v 411 := u2x0 h.g24.c2163 (neg2 b81)
  have b373 : v 373 := u8x3 (d15040 v h) (neg2 b81) b328 b280 (neg2 b62) b33 b138 (neg2 b69)
  have b7 : v 7 := u3x2 h.g23.c2051 (neg2 b373) (neg2 b62)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b283 : ¬ v 283 := u3x0 h.g15.c1355 (neg2 b81) b34
  have b331 : ¬ v 331 := u3x0 h.g19.c1727 (neg2 b81) b34
  have b281 : ¬ v 281 := u7x2 (d10015 v h) b4 (neg2 b85) b286 b283 b282 b285
  have b329 : ¬ v 329 := u7x4 (d10071 v h) b4 (neg2 b85) b334 b331 b333 b330
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  exact u4x4 (d10417 v h) b60 b414 b413 b411

theorem d15133 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 10 ∨ ¬ v 21 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b508 : ¬ v 508 := u7x0 (d15127 v h) b10 (neg2 b21) (neg2 b476) b33 b18 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b20 : ¬ v 20 := u5x0 (d15111 v h) (neg2 b476) b33 b18 (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b544 : ¬ v 544 := u7x0 (d14994 v h) b149 (neg2 b29) (neg2 b21) (neg2 b476) b18 b148
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b6 : v 6 := u15x0 (d15128 v h) b4 b99 b10 (neg2 b21) b328 b280 (neg2 b29) b184 b179 b444 b576 (neg2 b476) b18 (neg2 b69)
  have b81 : ¬ v 81 := u6x0 (d15132 v h) b4 (neg2 b476) b33 b18 (neg2 b69)
  have b26 : v 26 := u10x0 (d15119 v h) (neg2 b6) b4 b81 b10 (neg2 b21) b20 (neg2 b476) b18 (neg2 b69)
  have b58 : v 58 := u9x1 (d15131 v h) b81 b4 b10 (neg2 b21) (neg2 b476) b33 b18 (neg2 b69)
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  exact u10x10 (d14993 v h) b544 b508 (neg2 b379) b9 b4 b10 b373 b507 (neg2 b137) (neg2 b69)

theorem d15134 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 4 ∨ ¬ v 21 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : ¬ v 20 := u5x0 (d15111 v h) (neg2 b476) b33 b18 (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b87 : ¬ v 87 := u4x0 (d7132 v h) (neg2 b4) (neg2 b69) (neg2 b137)
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b32 : ¬ v 32 := u4x3 h.g4.c333 (neg2 b21) (neg2 b24) (neg2 b29)
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b58 : ¬ v 58 := u8x1 (d14220 v h) b1 b328 b280 b279 b327 (neg2 b62) (neg2 b84)
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b25 : ¬ v 25 := u4x2 h.g2.c197 (neg2 b3) (neg2 b4) (neg2 b26)
  have b81 : v 81 := u14x5 (d15124 v h) (neg2 b26) (neg2 b382) (neg2 b24) b58 (neg2 b4) (neg2 b21) (neg2 b29) b243 b444 b576 (neg2 b62) b18 (neg2 b69)
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b373 : v 373 := u8x3 (d15040 v h) (neg2 b81) b328 b280 (neg2 b62) b33 b138 (neg2 b69)
  exact u2x2 h.g23.c2047 (neg2 b373) b59

theorem d15135 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ v 373 ∨ ¬ v 377 ∨ ¬ v 38 ∨ v 5 ∨ v 612 ∨ ¬ v 102 ∨ v 444 ∨ v 576 ∨ v 33 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inl z))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b275 : ¬ v 275 := u9x0 (d15114 v h) (neg2 b22) (neg2 b38) b612 (neg2 b102) b444 b576 b33 (neg2 b69)
  have b323 : ¬ v 323 := u9x0 (d15117 v h) (neg2 b22) (neg2 b38) b612 (neg2 b102) b444 b576 b33 (neg2 b69)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  exact u5x5 (d10304 v h) b5 (neg2 b377) b374 b375 b373

theorem d15136 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ v 27 ∨ v 5 ∨ v 58 ∨ v 149 ∨ ¬ v 29 ∨ v 243 ∨ v 189 ∨ v 179 ∨ ¬ v 74 ∨ ¬ v 73 ∨ ¬ v 57 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : ¬ v 22 := fun z => rejected (Or.inl z)
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b112 : ¬ v 112 := u2x0 h.g7.c663 b22
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b114 : v 114 := u6x2 (d9788 v h) b58 (neg2 b73) b113 b17 b112
  have b79 : ¬ v 79 := u6x0 (d9813 v h) (neg2 b73) b149 b147 b148 b18
  have b98 : v 98 := u2x1 h.g7.c667 (neg2 b114)
  have b188 : v 188 := u6x3 (d9841 v h) b79 (neg2 b74) b189 b187 b27
  have b178 : v 178 := u6x5 (d9832 v h) b79 (neg2 b57) b179 b177 b5
  have b9 : v 9 := u5x1 (d10004 v h) (neg2 b98) b243 b242 b241
  have b31 : v 31 := u2x1 h.g11.c956 (neg2 b188)
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  exact u4x4 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29) (neg2 b31)

theorem d15137 (v : Nat → Prop) (h : Inputs v) : v 10 ∨ ¬ v 21 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : ¬ v 10 := fun z => rejected (Or.inl z)
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : ¬ v 20 := u5x0 (d15111 v h) (neg2 b476) b33 b18 (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b508 : ¬ v 508 := u7x0 (d15127 v h) b10 (neg2 b21) (neg2 b476) b33 b18 (neg2 b69)
  have b4 : v 4 := u7x0 (d15133 v h) b10 (neg2 b21) (neg2 b476) b33 b18 (neg2 b69)
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b87 : ¬ v 87 := u4x0 (d7132 v h) (neg2 b4) (neg2 b69) (neg2 b137)
  have b58 : ¬ v 58 := u8x1 (d14220 v h) b1 b328 b280 b279 b327 (neg2 b62) (neg2 b84)
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b32 : ¬ v 32 := u4x3 h.g4.c333 (neg2 b21) (neg2 b24) (neg2 b29)
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b26 : ¬ v 26 := u7x0 (d15134 v h) (neg2 b4) (neg2 b21) (neg2 b476) b33 b18 (neg2 b69)
  have b6 : v 6 := u12x0 (d15125 v h) b26 b99 b10 (neg2 b21) (neg2 b29) b444 b576 (neg2 b74) (neg2 b73) b18 (neg2 b69)
  have b5 : ¬ v 5 := u4x1 h.g0.c8 (neg2 b2) (neg2 b4) (neg2 b6)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b25 : v 25 := u15x0 (d15126 v h) b5 b58 b149 (neg2 b21) b119 (neg2 b29) b243 b189 b179 b444 b576 (neg2 b62) b18 (neg2 b69)
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b27 : ¬ v 27 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b25)
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b61 : ¬ v 61 := u3x1 h.g27.c2429 (neg2 b476) b27
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b22 : v 22 := u14x0 (d15136 v h) b27 b5 b58 b149 (neg2 b29) b243 b189 b179 (neg2 b74) (neg2 b73) (neg2 b57) b18 (neg2 b69)
  have b40 : ¬ v 40 := u4x3 h.g4.c363 (neg2 b22) (neg2 b24) (neg2 b38)
  have b373 : v 373 := u11x1 (d15135 v h) (neg2 b22) (neg2 b377) (neg2 b38) b5 b612 (neg2 b102) b444 b576 b33 (neg2 b69)
  have b35 : v 35 := u8x1 (d4989 v h) (neg2 b102) b40 b612 b508 b443 (neg2 b377) b444
  have b411 : ¬ v 411 := u4x3 h.g40.c3559 (neg2 b69) (neg2 b137) (neg2 b373)
  have b19 : ¬ v 19 := u4x0 h.g4.c352 (neg2 b22) (neg2 b35) (neg2 b38)
  exact u6x6 (d14728 v h) b19 b411 b444 b576 b18 (neg2 b69)

theorem d15138 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : ¬ v 20 := u5x0 (d15111 v h) (neg2 b476) b33 b18 (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b10 : v 10 := u6x0 (d15137 v h) (neg2 b21) (neg2 b476) b33 b18 (neg2 b69)
  have b25 : ¬ v 25 := u4x2 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b29)
  have b607 : ¬ v 607 := u2x0 (d8418 v h) b25
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b32 : ¬ v 32 := u4x3 h.g4.c333 (neg2 b21) (neg2 b24) (neg2 b29)
  have b16 : ¬ v 16 := u4x1 h.g2.c193 (neg2 b10) (neg2 b21) (neg2 b24)
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b411 : ¬ v 411 := u3x0 h.g24.c2172 (neg2 b382) b16
  have b19 : v 19 := u6x0 (d14728 v h) b411 b444 b576 b18 (neg2 b69)
  have b27 : ¬ v 27 := u4x2 h.g3.c323 (neg2 b19) (neg2 b21) (neg2 b29)
  have b6 : ¬ v 6 := u4x0 h.g2.c183 (neg2 b10) (neg2 b19) (neg2 b21)
  have b61 : ¬ v 61 := u3x1 h.g27.c2429 (neg2 b476) b27
  have b377 : ¬ v 377 := u12x2 (d14729 v h) b66 (neg2 b19) b27 b16 (neg2 b24) b444 b18 (neg2 b101) b607 b6 b60
  exact u2x2 h.g26.c2275 b377 b61

theorem d15140 (v : Nat → Prop) (h : Inputs v) : v 508 ∨ v 10 ∨ v 21 ∨ v 304 ∨ v 352 ∨ v 576 ∨ v 507 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : ¬ v 508 := fun z => rejected (Or.inl z)
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b304 : ¬ v 304 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b352 : ¬ v 352 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b379 : ¬ v 379 := u8x3 (d15055 v h) b10 b576 b508 b21 b507 b18 (neg2 b69)
  have b63 : ¬ v 63 := u9x0 (d14881 v h) b351 b303 b304 b10 b508 b352 b507 (neg2 b85)
  exact u2x2 h.g29.c2527 b379 b63

theorem d15141 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ ¬ v 22 ∨ ¬ v 27 ∨ v 25 ∨ v 58 ∨ ¬ v 6 ∨ ¬ v 24 ∨ ¬ v 508 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b59 : ¬ v 59 := u3x1 h.g29.c2553 (neg2 b508) b33
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b612 : ¬ v 612 := u3x0 (d13544 v h) (neg2 b508) (neg2 b476)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : ¬ v 20 := u5x0 (d15111 v h) (neg2 b476) b33 b18 (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b40 : ¬ v 40 := u4x3 h.g4.c363 (neg2 b22) (neg2 b24) (neg2 b38)
  have b275 : ¬ v 275 := u9x0 (d15114 v h) (neg2 b22) (neg2 b38) b612 (neg2 b102) b444 b576 b33 (neg2 b69)
  have b323 : ¬ v 323 := u9x0 (d15117 v h) (neg2 b22) (neg2 b38) b612 (neg2 b102) b444 b576 b33 (neg2 b69)
  have b66 : ¬ v 66 := u3x1 h.g29.c2559 (neg2 b508) b40
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b15 : v 15 := u5x0 (d10308 v h) (neg2 b382) b374 b375 b373
  have b5 : ¬ v 5 := u9x3 (d15112 v h) (neg2 b15) (neg2 b382) (neg2 b24) (neg2 b6) b444 b576 b18 (neg2 b69)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b377 : ¬ v 377 := u5x1 (d9716 v h) b59 b390 b5 b389
  have b35 : ¬ v 35 := u10x5 (d14242 v h) b58 b119 b25 (neg2 b27) b124 (neg2 b75) (neg2 b74) b33 b91
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  exact u3x3 h.g29.c2555 (neg2 b508) (neg2 b61) b35

theorem d15142 (v : Nat → Prop) (h : Inputs v) : ¬ v 123 ∨ ¬ v 27 ∨ ¬ v 6 ∨ v 81 ∨ v 10 ∨ ¬ v 29 ∨ ¬ v 62 ∨ v 252 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b123 : v 123 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b91 : v 91 := u2x1 h.g8.c692 (neg2 b123)
  have b9 : v 9 := u8x2 (d15097 v h) (neg2 b123) (neg2 b6) b81 b10 (neg2 b62) b252 (neg2 b69)
  have b5 : v 5 := u3x2 h.g10.c906 (neg2 b173) (neg2 b91)
  exact u4x4 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b27) (neg2 b29)

theorem d15143 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ v 58 ∨ v 4 ∨ v 149 ∨ ¬ v 29 ∨ ¬ v 101 ∨ v 243 ∨ v 330 ∨ v 282 ∨ ¬ v 73 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : ¬ v 22 := fun z => rejected (Or.inl z)
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b330 : ¬ v 330 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b282 : ¬ v 282 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b112 : ¬ v 112 := u2x0 h.g7.c663 b22
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b114 : v 114 := u6x2 (d9788 v h) b58 (neg2 b73) b113 b17 b112
  have b78 : v 78 := u6x0 (d9812 v h) (neg2 b73) b149 b147 b148 b18
  have b98 : v 98 := u2x1 h.g7.c667 (neg2 b114)
  have b26 : v 26 := u9x2 (d14246 v h) (neg2 b101) (neg2 b78) b4 (neg2 b85) b333 b285 b330 b282
  have b9 : v 9 := u5x1 (d10004 v h) (neg2 b98) b243 b242 b241
  exact u4x4 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b26) (neg2 b29)

theorem d15145 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ ¬ v 377 ∨ ¬ v 22 ∨ ¬ v 6 ∨ ¬ v 24 ∨ ¬ v 508 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b59 : ¬ v 59 := u3x1 h.g29.c2553 (neg2 b508) b33
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b612 : ¬ v 612 := u3x0 (d13544 v h) (neg2 b508) (neg2 b476)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : ¬ v 20 := u5x0 (d15111 v h) (neg2 b476) b33 b18 (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b40 : ¬ v 40 := u4x3 h.g4.c363 (neg2 b22) (neg2 b24) (neg2 b38)
  have b275 : ¬ v 275 := u9x0 (d15114 v h) (neg2 b22) (neg2 b38) b612 (neg2 b102) b444 b576 b33 (neg2 b69)
  have b323 : ¬ v 323 := u9x0 (d15117 v h) (neg2 b22) (neg2 b38) b612 (neg2 b102) b444 b576 b33 (neg2 b69)
  have b5 : v 5 := u11x4 (d15135 v h) (neg2 b22) b373 (neg2 b377) (neg2 b38) b612 (neg2 b102) b444 b576 b33 (neg2 b69)
  have b66 : ¬ v 66 := u3x1 h.g29.c2559 (neg2 b508) b40
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b15 : v 15 := u5x0 (d10308 v h) (neg2 b382) b374 b375 b373
  exact u9x9 (d15112 v h) (neg2 b15) (neg2 b382) (neg2 b24) (neg2 b5) (neg2 b6) b444 b576 b18 (neg2 b69)

theorem d15146 (v : Nat → Prop) (h : Inputs v) : v 38 ∨ v 58 ∨ v 4 ∨ v 10 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : ¬ v 38 := fun z => rejected (Or.inl z)
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b282 : ¬ v 282 := u2x0 h.g15.c1338 (neg2 b62)
  have b330 : ¬ v 330 := u2x0 h.g19.c1710 (neg2 b62)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : ¬ v 20 := u5x0 (d15111 v h) (neg2 b476) b33 b18 (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b22 : v 22 := u12x0 (d15143 v h) b58 b4 b149 (neg2 b29) (neg2 b101) b243 b330 b282 (neg2 b73) b18 (neg2 b69)
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b352 : ¬ v 352 := u3x0 (d13653 v h) b208 (neg2 b69)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b304 : ¬ v 304 := u7x0 (d12715 v h) b207 (neg2 b36) b208 (neg2 b102) b242 (neg2 b69)
  have b21 : ¬ v 21 := u5x0 (d15138 v h) (neg2 b476) b33 b18 (neg2 b69)
  have b508 : v 508 := u9x0 (d15140 v h) b10 b21 b304 b352 b576 b507 b18 (neg2 b69)
  have b59 : ¬ v 59 := u3x1 h.g29.c2553 (neg2 b508) b33
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b6 : v 6 := u9x0 (d15107 v h) b4 b373 b544 (neg2 b508) b444 (neg2 b476) b18 (neg2 b69)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b81 : ¬ v 81 := u6x0 (d15132 v h) b4 (neg2 b476) b33 b18 (neg2 b69)
  have b259 : v 259 := u6x2 (d9888 v h) b81 (neg2 b73) b21 b257 b258
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  have b64 : ¬ v 64 := u3x1 h.g29.c2557 (neg2 b508) b38
  have b123 : v 123 := u6x4 (d9796 v h) b58 (neg2 b75) b124 b33 b122
  have b380 : v 380 := u2x0 h.g30.c2653 b64
  have b95 : ¬ v 95 := u2x1 h.g8.c693 (neg2 b123)
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b19 : ¬ v 19 := u4x2 h.g2.c186 (neg2 b6) (neg2 b16) (neg2 b24)
  have b12 : ¬ v 12 := u4x0 h.g2.c195 (neg2 b16) (neg2 b22) (neg2 b24)
  have b411 : v 411 := u6x1 (d14728 v h) b19 b444 b576 b18 (neg2 b69)
  exact u3x3 h.g24.c2170 (neg2 b411) (neg2 b380) b12

theorem d15147 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 4 ∨ v 10 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : ¬ v 58 := fun z => rejected (Or.inl z)
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b20 : ¬ v 20 := u5x0 (d15111 v h) (neg2 b476) b33 b18 (neg2 b69)
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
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
  have b21 : ¬ v 21 := u5x0 (d15138 v h) (neg2 b476) b33 b18 (neg2 b69)
  have b508 : v 508 := u9x0 (d15140 v h) b10 b21 b304 b352 b576 b507 b18 (neg2 b69)
  have b59 : ¬ v 59 := u3x1 h.g29.c2553 (neg2 b508) b33
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b6 : v 6 := u9x0 (d15107 v h) b4 b373 b544 (neg2 b508) b444 (neg2 b476) b18 (neg2 b69)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b81 : ¬ v 81 := u6x0 (d15132 v h) b4 (neg2 b476) b33 b18 (neg2 b69)
  have b259 : v 259 := u6x2 (d9888 v h) b81 (neg2 b73) b21 b257 b258
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b330 : ¬ v 330 := u2x0 h.g19.c1710 (neg2 b62)
  have b282 : ¬ v 282 := u2x0 h.g15.c1338 (neg2 b62)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b22 : v 22 := u12x0 (d15143 v h) b58 b4 b149 (neg2 b29) (neg2 b101) b243 b330 b282 (neg2 b73) b18 (neg2 b69)
  have b38 : v 38 := u8x0 (d15146 v h) b58 b4 b10 (neg2 b476) b33 b18 (neg2 b69)
  have b377 : ¬ v 377 := u10x1 (d15145 v h) (neg2 b38) (neg2 b22) (neg2 b6) (neg2 b24) (neg2 b508) (neg2 b476) b33 b18 (neg2 b69)
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  exact u12x12 (d15141 v h) (neg2 b38) (neg2 b22) (neg2 b27) b25 b58 (neg2 b6) (neg2 b24) (neg2 b508) (neg2 b476) b33 b18 (neg2 b69)

theorem d15148 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 10 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b20 : ¬ v 20 := u5x0 (d15111 v h) (neg2 b476) b33 b18 (neg2 b69)
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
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
  have b21 : ¬ v 21 := u5x0 (d15138 v h) (neg2 b476) b33 b18 (neg2 b69)
  have b508 : v 508 := u9x0 (d15140 v h) b10 b21 b304 b352 b576 b507 b18 (neg2 b69)
  have b59 : ¬ v 59 := u3x1 h.g29.c2553 (neg2 b508) b33
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b81 : ¬ v 81 := u6x0 (d15132 v h) b4 (neg2 b476) b33 b18 (neg2 b69)
  have b259 : v 259 := u6x2 (d9888 v h) b81 (neg2 b73) b21 b257 b258
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b6 : v 6 := u9x0 (d15107 v h) b4 b373 b544 (neg2 b508) b444 (neg2 b476) b18 (neg2 b69)
  have b58 : v 58 := u7x0 (d15147 v h) b4 b10 (neg2 b476) b33 b18 (neg2 b69)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b1 : v 1 := u8x0 (d14220 v h) (neg2 b58) b328 b280 b279 b327 (neg2 b62) (neg2 b84)
  have b19 : v 19 := u6x0 (d14728 v h) b411 b444 b576 b18 (neg2 b69)
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b16 : ¬ v 16 := u4x1 h.g2.c186 (neg2 b6) (neg2 b19) (neg2 b24)
  have b178 : v 178 := u6x5 (d9833 v h) (neg2 b58) (neg2 b57) b179 b177 b5
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b253 : v 253 := u6x5 (d9884 v h) b81 (neg2 b72) b254 b10 b252
  have b14 : ¬ v 14 := u4x3 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3)
  exact u2x2 h.g14.c1218 (neg2 b253) b14

theorem d15149 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 27 ∨ ¬ v 24 ∨ v 81 ∨ ¬ v 4 ∨ ¬ v 29 ∨ v 444 ∨ v 576 ∨ ¬ v 476 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b5 : v 5 := u3x2 h.g10.c906 (neg2 b173) (neg2 b91)
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b382 : ¬ v 382 := u11x2 (d15122 v h) (neg2 b91) b9 (neg2 b24) (neg2 b4) b81 b444 b576 (neg2 b57) b18 (neg2 b69)
  have b32 : ¬ v 32 := u7x2 (d15091 v h) (neg2 b91) b9 b81 (neg2 b27) (neg2 b57) (neg2 b69)
  have b66 : v 66 := u2x1 h.g37.c3247 b382
  exact u3x3 h.g28.c2433 (neg2 b476) (neg2 b66) b32

theorem d15151 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 38 ∨ v 6 ∨ v 10 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b4 : v 4 := u6x0 (d15148 v h) b10 (neg2 b476) b33 b18 (neg2 b69)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b20 : ¬ v 20 := u5x0 (d15111 v h) (neg2 b476) b33 b18 (neg2 b69)
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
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
  have b21 : ¬ v 21 := u5x0 (d15138 v h) (neg2 b476) b33 b18 (neg2 b69)
  have b508 : v 508 := u9x0 (d15140 v h) b10 b21 b304 b352 b576 b507 b18 (neg2 b69)
  have b59 : ¬ v 59 := u3x1 h.g29.c2553 (neg2 b508) b33
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b612 : ¬ v 612 := u3x0 (d13544 v h) (neg2 b508) (neg2 b476)
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b147 : v 147 := u9x0 (d14574 v h) (neg2 b4) b5 b149 b18 b100 (neg2 b62) b6 (neg2 b69)
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b275 : ¬ v 275 := u9x0 (d15114 v h) (neg2 b22) (neg2 b38) b612 (neg2 b102) b444 b576 b33 (neg2 b69)
  have b323 : ¬ v 323 := u9x0 (d15117 v h) (neg2 b22) (neg2 b38) b612 (neg2 b102) b444 b576 b33 (neg2 b69)
  have b377 : ¬ v 377 := u11x2 (d15135 v h) (neg2 b22) b373 (neg2 b38) b5 b612 (neg2 b102) b444 b576 b33 (neg2 b69)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b35 : v 35 := u3x2 h.g29.c2555 (neg2 b508) (neg2 b61)
  have b411 : ¬ v 411 := u7x3 (d14473 v h) (neg2 b508) b374 b375 b373 (neg2 b476) (neg2 b61)
  have b19 : ¬ v 19 := u4x0 h.g4.c352 (neg2 b22) (neg2 b35) (neg2 b38)
  exact u6x6 (d14728 v h) b19 b411 b444 b576 b18 (neg2 b69)

theorem d15152 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ v 6 ∨ v 10 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b21 : ¬ v 21 := u5x0 (d15138 v h) (neg2 b476) b33 b18 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b20 : ¬ v 20 := u5x0 (d15111 v h) (neg2 b476) b33 b18 (neg2 b69)
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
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
  have b508 : v 508 := u9x0 (d15140 v h) b10 b21 b304 b352 b576 b507 b18 (neg2 b69)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b259 : v 259 := u6x2 (d9888 v h) b81 (neg2 b73) b21 b257 b258
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b4 : v 4 := u6x0 (d15148 v h) b10 (neg2 b476) b33 b18 (neg2 b69)
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b58 : ¬ v 58 := u8x1 (d14220 v h) b1 b328 b280 b279 b327 (neg2 b62) (neg2 b84)
  have b59 : ¬ v 59 := u3x1 h.g29.c2553 (neg2 b508) b33
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b612 : ¬ v 612 := u3x0 (d13544 v h) (neg2 b508) (neg2 b476)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b91 : ¬ v 91 := u11x0 (d15149 v h) (neg2 b27) (neg2 b24) b81 (neg2 b4) (neg2 b29) b444 b576 (neg2 b476) b18 (neg2 b69)
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b5 : v 5 := u8x0 (d15151 v h) (neg2 b38) b6 b10 (neg2 b476) b33 b18 (neg2 b69)
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b98 : ¬ v 98 := u5x0 (d10004 v h) b9 b243 b242 b241
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b40 : ¬ v 40 := u4x3 h.g4.c363 (neg2 b22) (neg2 b24) (neg2 b38)
  have b275 : ¬ v 275 := u9x0 (d15114 v h) (neg2 b22) (neg2 b38) b612 (neg2 b102) b444 b576 b33 (neg2 b69)
  have b323 : ¬ v 323 := u9x0 (d15117 v h) (neg2 b22) (neg2 b38) b612 (neg2 b102) b444 b576 b33 (neg2 b69)
  have b66 : ¬ v 66 := u3x1 h.g29.c2559 (neg2 b508) b40
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b15 : v 15 := u5x0 (d10308 v h) (neg2 b382) b374 b375 b373
  have b16 : ¬ v 16 := u4x3 h.g0.c13 (neg2 b2) (neg2 b15) (neg2 b4)
  have b19 : ¬ v 19 := u4x2 h.g0.c46 (neg2 b5) (neg2 b15) (neg2 b24)
  have b411 : ¬ v 411 := u3x0 h.g24.c2172 (neg2 b382) b16
  exact u6x6 (d14728 v h) b19 b411 b444 b576 b18 (neg2 b69)

theorem d15156 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ v 27 ∨ v 21 ∨ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g41.c3846 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b101 : ¬ v 101 := u4x0 (d10462 v h) b29 b243 b242
  exact u4x4 (d10309 v h) b101 b208 b207 b206

theorem d15161 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 35 ∨ v 40 ∨ ¬ v 102 ∨ v 411 ∨ v 612 ∨ v 508 ∨ ¬ v 379 ∨ ¬ v 377 ∨ v 60 ∨ v 6 ∨ v 10 ∨ v 507 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b281 : ¬ v 281 := u7x0 (d8780 v h) b507 b40 b34 b612 b508 (neg2 b102)
  have b37 : v 37 := u10x5 (d14012 v h) (neg2 b102) (neg2 b379) b508 b612 b34 b10 b411 b507 b60
  have b421 : ¬ v 421 := u2x0 h.g25.c2213 b281
  have b429 : ¬ v 429 := u2x0 h.g25.c2235 b281
  have b422 : v 422 := u5x3 (d9904 v h) b60 (neg2 b377) b6 b421
  have b430 : v 430 := u5x3 (d9912 v h) b60 (neg2 b379) b10 b429
  have b51 : v 51 := u2x1 h.g25.c2218 (neg2 b422)
  have b53 : v 53 := u2x1 h.g25.c2240 (neg2 b430)
  exact u4x4 h.g6.c547 (neg2 b35) (neg2 b37) (neg2 b51) (neg2 b53)

theorem d15165 (v : Nat → Prop) (h : Inputs v) : ¬ v 193 ∨ ¬ v 9 ∨ ¬ v 102 ∨ ¬ v 2 ∨ v 21 ∨ v 411 ∨ v 575 ∨ v 612 ∨ v 508 ∨ ¬ v 379 ∨ v 576 ∨ ¬ v 381 ∨ v 60 ∨ v 10 ∨ v 33 ∨ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b193 : v 193 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b381 : v 381 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b93 : v 93 := u2x1 h.g11.c968 (neg2 b193)
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b13 : v 13 := u9x0 (d14471 v h) b576 (neg2 b381) b508 b21 b575 b59 b33 (neg2 b93)
  have b37 : ¬ v 37 := u4x2 h.g1.c108 (neg2 b9) (neg2 b13) (neg2 b39)
  have b34 : ¬ v 34 := u4x2 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b39)
  exact u10x10 (d14012 v h) (neg2 b102) (neg2 b379) b508 b612 b34 b37 b10 b411 b507 b60

theorem d15166 (v : Nat → Prop) (h : Inputs v) : ¬ v 375 ∨ v 35 ∨ v 5 ∨ v 443 ∨ v 508 ∨ v 444 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b335 : ¬ v 335 := u3x1 h.g23.c2066 (neg2 b375) b5
  have b509 : v 509 := u4x2 (d10463 v h) (neg2 b323) b33 b508
  have b445 : v 445 := u4x1 (d10342 v h) b335 b443 b444
  have b287 : ¬ v 287 := u3x1 h.g29.c2563 (neg2 b509) b35
  exact u2x2 h.g26.c2308 (neg2 b445) b287

theorem d15167 (v : Nat → Prop) (h : Inputs v) : ¬ v 374 ∨ v 5 ∨ v 21 ∨ v 443 ∨ v 508 ∨ v 444 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b287 : ¬ v 287 := u3x1 h.g23.c2058 (neg2 b374) b5
  have b509 : ¬ v 509 := u3x0 h.g29.c2561 (neg2 b275) b33
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  exact u5x5 (d10345 v h) b21 (neg2 b347) b445 b443 b444

theorem d15168 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 21 ∨ v 508 ∨ v 75 ∨ v 444 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b81 : v 81 := u2x1 h.g13.c1141 b75
  have b443 : ¬ v 443 := u2x0 h.g26.c2289 (neg2 b81)
  have b374 : ¬ v 374 := u7x0 (d15167 v h) b5 b21 b443 b508 b444 b33
  have b375 : v 375 := u3x2 (d8150 v h) b75 b374
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b335 : ¬ v 335 := u3x1 h.g23.c2066 (neg2 b375) b5
  have b509 : v 509 := u4x2 (d10463 v h) (neg2 b323) b33 b508
  have b445 : v 445 := u4x1 (d10342 v h) b335 b443 b444
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  exact u3x3 h.g26.c2312 (neg2 b445) (neg2 b299) b21

theorem d15171 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 347 ∨ v 73 ∨ v 21 ∨ v 547 ∨ v 443 ∨ v 575 ∨ v 508 ∨ v 576 ∨ v 548 ∨ v 444 ∨ v 507 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b445 : v 445 := u5x2 (d10345 v h) b21 (neg2 b347) b443 b444
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b550 : ¬ v 550 := u3x0 h.g32.c2781 (neg2 b347) b21
  have b93 : ¬ v 93 := u9x8 (d13753 v h) b575 b21 b508 b576 b19 b443 b444 b507
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b172 : v 172 := u3x1 (d10327 v h) b73 b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  exact u6x6 (d10148 v h) b19 (neg2 b287) (neg2 b86) b548 b547 b550

theorem d15173 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 73 ∨ v 21 ∨ v 547 ∨ v 443 ∨ v 575 ∨ v 508 ∨ v 576 ∨ v 548 ∨ v 444 ∨ v 507 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b93 : ¬ v 93 := u9x8 (d13753 v h) b575 b21 b508 b576 b19 b443 b444 b507
  have b347 : ¬ v 347 := u12x1 (d15171 v h) b19 b73 b21 b547 b443 b575 b508 b576 b548 b444 b507
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b172 : v 172 := u3x1 (d10327 v h) b73 b173
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b445 : ¬ v 445 := u3x0 h.g26.c2312 (neg2 b299) b21
  have b550 : v 550 := u6x5 (d10150 v h) b21 (neg2 b299) (neg2 b86) b548 b547
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  exact u3x3 h.g32.c2779 (neg2 b550) (neg2 b335) b19

theorem d15178 (v : Nat → Prop) (h : Inputs v) : ¬ v 375 ∨ v 2 ∨ v 508 ∨ ¬ v 379 ∨ v 60 ∨ v 10 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b329 : ¬ v 329 := u3x1 h.g23.c2065 (neg2 b375) b2
  have b509 : v 509 := u4x2 (d10463 v h) (neg2 b323) b33 b508
  have b430 : ¬ v 430 := u2x0 h.g25.c2238 b329
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b429 : v 429 := u5x4 (d9912 v h) b60 (neg2 b379) b10 b430
  exact u2x2 h.g25.c2236 (neg2 b429) (neg2 b299)

theorem d15180 (v : Nat → Prop) (h : Inputs v) : ¬ v 375 ∨ v 9 ∨ ¬ v 25 ∨ v 35 ∨ ¬ v 27 ∨ ¬ v 377 ∨ v 63 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b347 : ¬ v 347 := u3x1 h.g23.c2068 (neg2 b375) b9
  have b514 : ¬ v 514 := u2x0 h.g29.c2584 (neg2 b323)
  have b522 : ¬ v 522 := u2x0 h.g30.c2605 b347
  have b513 : v 513 := u4x1 (d9770 v h) b63 b514 b33
  have b521 : v 521 := u5x4 (d9980 v h) b63 (neg2 b377) b35 b522
  have b41 : v 41 := u2x1 h.g29.c2582 (neg2 b513)
  have b43 : v 43 := u2x1 h.g30.c2604 (neg2 b521)
  exact u4x4 h.g5.c450 (neg2 b25) (neg2 b27) (neg2 b41) (neg2 b43)

theorem d15182 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ v 508 ∨ ¬ v 379 ∨ v 60 ∨ v 10 ∨ v 33 ∨ v 373 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inl z))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b375 : ¬ v 375 := u7x0 (d15178 v h) b2 b508 (neg2 b379) b60 b10 b33
  have b374 : v 374 := u5x2 (d10307 v h) (neg2 b376) b2 b375 b373
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b281 : ¬ v 281 := u3x1 h.g23.c2057 (neg2 b374) b2
  have b509 : ¬ v 509 := u3x0 h.g29.c2561 (neg2 b275) b33
  have b429 : ¬ v 429 := u2x0 h.g25.c2235 b281
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b430 : v 430 := u5x3 (d9912 v h) b60 (neg2 b379) b10 b429
  exact u2x2 h.g25.c2239 (neg2 b430) (neg2 b347)

theorem d15184 (v : Nat → Prop) (h : Inputs v) : ¬ v 375 ∨ ¬ v 26 ∨ ¬ v 102 ∨ v 5 ∨ ¬ v 27 ∨ v 443 ∨ v 411 ∨ v 612 ∨ v 508 ∨ ¬ v 379 ∨ ¬ v 377 ∨ v 60 ∨ v 6 ∨ v 444 ∨ v 10 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b335 : ¬ v 335 := u3x1 h.g23.c2066 (neg2 b375) b5
  have b35 : v 35 := u7x1 (d15166 v h) (neg2 b375) b5 b443 b508 b444 b33
  have b509 : v 509 := u4x2 (d10463 v h) (neg2 b323) b33 b508
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  have b445 : v 445 := u4x1 (d10342 v h) b335 b443 b444
  have b34 : ¬ v 34 := u4x2 h.g5.c428 (neg2 b26) (neg2 b27) (neg2 b35)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b37 : v 37 := u5x0 (d10275 v h) (neg2 b299) b614 b612 (neg2 b102)
  have b40 : v 40 := u13x2 (d15161 v h) b34 (neg2 b35) (neg2 b102) b411 b612 b508 (neg2 b379) (neg2 b377) b60 b6 b10 b507
  exact u5x5 (d8210 v h) (neg2 b445) (neg2 b40) (neg2 b317) (neg2 b37) (neg2 b299)

theorem d15186 (v : Nat → Prop) (h : Inputs v) : ¬ v 375 ∨ ¬ v 26 ∨ v 5 ∨ v 29 ∨ ¬ v 376 ∨ v 63 ∨ v 61 ∨ v 33 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b335 : ¬ v 335 := u3x1 h.g23.c2066 (neg2 b375) b5
  have b514 : ¬ v 514 := u2x0 h.g29.c2584 (neg2 b323)
  have b509 : v 509 := u4x2 (d10463 v h) (neg2 b323) b33 b508
  have b454 : ¬ v 454 := u2x0 h.g26.c2342 b335
  have b513 : v 513 := u4x1 (d9770 v h) b63 b514 b33
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b453 : v 453 := u5x2 (d9928 v h) b61 (neg2 b376) b18 b454
  have b41 : v 41 := u2x1 h.g29.c2582 (neg2 b513)
  have b477 : ¬ v 477 := u3x0 h.g28.c2438 (neg2 b299) b29
  have b42 : v 42 := u2x1 h.g26.c2341 (neg2 b453)
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  exact u4x4 h.g5.c449 (neg2 b25) (neg2 b26) (neg2 b41) (neg2 b42)

theorem d15187 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 5 ∨ v 29 ∨ ¬ v 376 ∨ v 63 ∨ v 61 ∨ v 75 ∨ v 33 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b81 : v 81 := u2x1 h.g13.c1141 b75
  have b475 : ¬ v 475 := u2x0 h.g27.c2415 (neg2 b81)
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b375 : ¬ v 375 := u10x0 (d15186 v h) (neg2 b26) b5 b29 (neg2 b376) b63 b61 b33 b18 b476
  have b374 : v 374 := u3x1 (d8150 v h) b75 b375
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b287 : ¬ v 287 := u3x1 h.g23.c2058 (neg2 b374) b5
  have b513 : ¬ v 513 := u2x0 h.g29.c2581 (neg2 b275)
  have b509 : ¬ v 509 := u3x0 h.g29.c2561 (neg2 b275) b33
  have b453 : ¬ v 453 := u2x0 h.g26.c2339 b287
  have b514 : v 514 := u4x2 (d9770 v h) b63 b513 b33
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b454 : v 454 := u5x4 (d9928 v h) b61 (neg2 b376) b453 b18
  have b49 : v 49 := u2x1 h.g29.c2585 (neg2 b514)
  have b477 : v 477 := u5x2 (d10362 v h) (neg2 b347) b29 b476 b475
  have b50 : v 50 := u2x1 h.g26.c2344 (neg2 b454)
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  exact u4x4 h.g5.c477 (neg2 b25) (neg2 b26) (neg2 b49) (neg2 b50)

theorem d15188 (v : Nat → Prop) (h : Inputs v) : ¬ v 375 ∨ v 26 ∨ v 136 ∨ v 29 ∨ v 137 ∨ v 475 ∨ v 411 ∨ v 508 ∨ v 60 ∨ v 33 ∨ v 138 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b413 : ¬ v 413 := u5x0 (d10395 v h) (neg2 b375) b137 b136 b138
  have b509 : v 509 := u4x2 (d10463 v h) (neg2 b323) b33 b508
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b477 : ¬ v 477 := u3x0 h.g28.c2438 (neg2 b299) b29
  exact u5x5 (d10361 v h) b26 (neg2 b329) b477 b476 b475

theorem d15189 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 136 ∨ v 29 ∨ v 137 ∨ v 508 ∨ ¬ v 379 ∨ v 60 ∨ v 75 ∨ v 10 ∨ v 33 ∨ v 138 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b81 : v 81 := u2x1 h.g13.c1141 b75
  have b475 : ¬ v 475 := u2x0 h.g27.c2415 (neg2 b81)
  have b411 : ¬ v 411 := u2x0 h.g24.c2163 (neg2 b81)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b375 : ¬ v 375 := u12x0 (d15188 v h) b26 b136 b29 b137 b475 b411 b508 b60 b33 b138 b476
  have b374 : v 374 := u3x1 (d8150 v h) b75 b375
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b509 : ¬ v 509 := u3x0 h.g29.c2561 (neg2 b275) b33
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b430 : ¬ v 430 := u2x0 h.g25.c2239 (neg2 b347)
  have b477 : v 477 := u5x2 (d10362 v h) (neg2 b347) b29 b476 b475
  have b429 : v 429 := u5x4 (d9912 v h) b60 (neg2 b379) b10 b430
  have b281 : ¬ v 281 := u3x1 h.g28.c2436 (neg2 b477) b26
  exact u2x2 h.g25.c2235 (neg2 b429) b281

theorem d15190 (v : Nat → Prop) (h : Inputs v) : ¬ v 375 ∨ v 8 ∨ v 136 ∨ v 29 ∨ v 137 ∨ v 475 ∨ v 411 ∨ v 508 ∨ v 60 ∨ v 33 ∨ v 138 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b413 : ¬ v 413 := u5x0 (d10395 v h) (neg2 b375) b137 b136 b138
  have b509 : v 509 := u4x2 (d10463 v h) (neg2 b323) b33 b508
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b341 : ¬ v 341 := u3x1 h.g25.c2193 (neg2 b414) b8
  have b477 : ¬ v 477 := u3x0 h.g28.c2438 (neg2 b299) b29
  exact u4x4 (d10359 v h) b341 b477 b476 b475

theorem d15191 (v : Nat → Prop) (h : Inputs v) : v 136 ∨ v 29 ∨ v 137 ∨ v 68 ∨ v 10 ∨ v 33 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b136 : ¬ v 136 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b60 : ¬ v 60 := u4x0 (d10398 v h) b68 b69 b70
  have b63 : ¬ v 63 := u4x0 (d10549 v h) b68 b69 b70
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b2 : v 2 := u7x0 (d15182 v h) b508 (neg2 b379) b60 b10 b33 b373
  have b75 : ¬ v 75 := u5x1 (d10407 v h) b33 b68 b69 b70
  have b81 : v 81 := u2x1 h.g13.c1141 b75
  have b475 : ¬ v 475 := u2x0 h.g27.c2415 (neg2 b81)
  have b411 : ¬ v 411 := u2x0 h.g24.c2163 (neg2 b81)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b61 : ¬ v 61 := u4x0 (d10402 v h) b68 b69 b70
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b72 : v 72 := u4x0 (d10380 v h) b137 b136 b138
  have b3 : v 3 := u4x0 (d10472 v h) (neg2 b72) b68 b69
  have b26 : v 26 := u12x0 (d15189 v h) b136 b29 b137 b508 (neg2 b379) b60 b75 b10 b33 b138 b476
  have b5 : v 5 := u10x1 (d15187 v h) (neg2 b26) b29 (neg2 b376) b63 b61 b75 b33 b18 b476
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b8 : ¬ v 8 := u6x2 (d6855 v h) b10 b27 (neg2 b5) (neg2 b3) (neg2 b2)
  have b375 : ¬ v 375 := u12x0 (d15190 v h) b8 b136 b29 b137 b475 b411 b508 b60 b33 b138 b476
  have b374 : v 374 := u3x1 (d8150 v h) b75 b375
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b509 : ¬ v 509 := u3x0 h.g29.c2561 (neg2 b275) b33
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b477 : v 477 := u5x2 (d10362 v h) (neg2 b347) b29 b476 b475
  have b414 : ¬ v 414 := u3x0 h.g25.c2194 (neg2 b347) b10
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  exact u3x3 h.g24.c2185 (neg2 b413) (neg2 b293) b8

theorem d15192 (v : Nat → Prop) (h : Inputs v) : v 275 ∨ ¬ v 25 ∨ ¬ v 27 ∨ v 5 ∨ ¬ v 136 ∨ v 68 ∨ v 444 ∨ v 33 ∨ v 70 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : ¬ v 275 := fun z => rejected (Or.inl z)
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b75 : ¬ v 75 := u5x1 (d10407 v h) b33 b68 b69 b70
  have b81 : v 81 := u2x1 h.g13.c1141 b75
  have b34 : v 34 := u3x2 h.g8.c757 (neg2 b136) (neg2 b81)
  have b443 : ¬ v 443 := u2x0 h.g26.c2289 (neg2 b81)
  have b63 : ¬ v 63 := u4x0 (d10549 v h) b68 b69 b70
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b61 : ¬ v 61 := u4x0 (d10402 v h) b68 b69 b70
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b375 : v 375 := u3x2 (d8150 v h) b75 b374
  have b390 : v 390 := u5x2 (d9716 v h) b59 (neg2 b377) b5 b389
  have b35 : v 35 := u7x1 (d15166 v h) (neg2 b375) b5 b443 b508 b444 b33
  have b51 : v 51 := u2x1 h.g23.c2092 (neg2 b390)
  have b49 : ¬ v 49 := u4x2 h.g5.c478 (neg2 b25) (neg2 b27) (neg2 b51)
  have b50 : ¬ v 50 := u4x2 h.g6.c540 (neg2 b34) (neg2 b35) (neg2 b51)
  have b77 : ¬ v 77 := u5x1 (d10408 v h) b49 b68 b69 b70
  have b83 : ¬ v 83 := u3x1 h.g8.c759 (neg2 b136) b50
  exact u2x2 h.g18.c1651 b77 b83

theorem d15193 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 136 ∨ v 29 ∨ v 68 ∨ v 444 ∨ v 10 ∨ v 33 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b75 : ¬ v 75 := u5x1 (d10407 v h) b33 b68 b69 b70
  have b81 : v 81 := u2x1 h.g13.c1141 b75
  have b475 : ¬ v 475 := u2x0 h.g27.c2415 (neg2 b81)
  have b411 : ¬ v 411 := u2x0 h.g24.c2163 (neg2 b81)
  have b63 : ¬ v 63 := u4x0 (d10549 v h) b68 b69 b70
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b60 : ¬ v 60 := u4x0 (d10398 v h) b68 b69 b70
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b61 : ¬ v 61 := u4x0 (d10402 v h) b68 b69 b70
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b26 : ¬ v 26 := u10x0 (d15187 v h) b5 b29 (neg2 b376) b63 b61 b75 b33 b18 b476
  have b27 : v 27 := u8x2 (d14688 v h) b26 b411 b18 b476 b444 b475 b60
  have b25 : v 25 := u4x2 (d5136 v h) (neg2 b136) b26 b68
  have b275 : v 275 := u10x0 (d15192 v h) (neg2 b25) (neg2 b27) b5 (neg2 b136) b68 b444 b33 b70 b69
  have b509 : ¬ v 509 := u3x0 h.g29.c2561 (neg2 b275) b33
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b430 : ¬ v 430 := u2x0 h.g25.c2239 (neg2 b347)
  have b477 : v 477 := u5x2 (d10362 v h) (neg2 b347) b29 b476 b475
  have b429 : v 429 := u5x4 (d9912 v h) b60 (neg2 b379) b10 b430
  have b281 : ¬ v 281 := u3x1 h.g28.c2436 (neg2 b477) b26
  exact u2x2 h.g25.c2235 (neg2 b429) b281

theorem d15194 (v : Nat → Prop) (h : Inputs v) : ¬ v 509 ∨ v 27 ∨ v 35 ∨ v 29 ∨ ¬ v 81 ∨ v 444 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b443 : ¬ v 443 := u2x0 h.g26.c2289 (neg2 b81)
  have b475 : ¬ v 475 := u2x0 h.g27.c2415 (neg2 b81)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b287 : ¬ v 287 := u3x1 h.g29.c2563 (neg2 b509) b35
  have b477 : ¬ v 477 := u3x0 h.g28.c2438 (neg2 b299) b29
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b335 : ¬ v 335 := u5x0 (d10366 v h) b27 b477 b476 b475
  exact u4x4 (d10342 v h) b335 b445 b443 b444

theorem d15195 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 35 ∨ v 29 ∨ v 508 ∨ ¬ v 81 ∨ v 444 ∨ v 507 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b443 : ¬ v 443 := u2x0 h.g26.c2289 (neg2 b81)
  have b475 : ¬ v 475 := u2x0 h.g27.c2415 (neg2 b81)
  have b509 : ¬ v 509 := u7x0 (d15194 v h) b27 b35 b29 (neg2 b81) b444 b476
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b335 : ¬ v 335 := u5x1 (d10121 v h) b35 b509 b508 b507
  have b477 : v 477 := u5x2 (d10362 v h) (neg2 b347) b29 b476 b475
  have b445 : v 445 := u4x1 (d10342 v h) b335 b443 b444
  have b287 : ¬ v 287 := u3x1 h.g28.c2437 (neg2 b477) b27
  exact u2x2 h.g26.c2308 (neg2 b445) b287

theorem d15196 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 137 ∨ v 68 ∨ v 6 ∨ v 444 ∨ v 10 ∨ v 33 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b60 : ¬ v 60 := u4x0 (d10398 v h) b68 b69 b70
  have b63 : ¬ v 63 := u4x0 (d10549 v h) b68 b69 b70
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b2 : v 2 := u7x0 (d15182 v h) b508 (neg2 b379) b60 b10 b33 b373
  have b75 : ¬ v 75 := u5x1 (d10407 v h) b33 b68 b69 b70
  have b81 : v 81 := u2x1 h.g13.c1141 b75
  have b475 : ¬ v 475 := u2x0 h.g27.c2415 (neg2 b81)
  have b61 : ¬ v 61 := u4x0 (d10402 v h) b68 b69 b70
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b136 : v 136 := u9x0 (d15191 v h) b29 b137 b68 b10 b33 b18 b69 b476
  have b34 : v 34 := u3x2 h.g8.c757 (neg2 b136) (neg2 b81)
  have b5 : v 5 := u10x0 (d15193 v h) (neg2 b136) b29 b68 b444 b10 b33 b18 b69 b476
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b27 : v 27 := u8x0 (d15195 v h) b35 b29 b508 (neg2 b81) b444 b507 b476
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b25 : v 25 := u4x2 (d5136 v h) (neg2 b136) b26 b68
  have b9 : ¬ v 9 := u8x6 (d5741 v h) (neg2 b136) b475 b476 b6 b26 b10 (neg2 b5)
  have b375 : ¬ v 375 := u8x0 (d15180 v h) b9 (neg2 b25) b35 (neg2 b27) (neg2 b377) b63 b33
  have b299 : ¬ v 299 := u5x3 (d10590 v h) b9 b375 b373 (neg2 b379)
  have b513 : ¬ v 513 := u2x0 h.g29.c2580 b299
  have b521 : ¬ v 521 := u2x0 h.g30.c2602 b299
  have b514 : v 514 := u4x2 (d9770 v h) b63 b513 b33
  have b522 : v 522 := u5x3 (d9980 v h) b63 (neg2 b377) b35 b521
  have b49 : v 49 := u2x1 h.g29.c2585 (neg2 b514)
  have b51 : v 51 := u2x1 h.g30.c2607 (neg2 b522)
  exact u4x4 h.g5.c478 (neg2 b25) (neg2 b27) (neg2 b49) (neg2 b51)

theorem d15197 (v : Nat → Prop) (h : Inputs v) : ¬ v 375 ∨ v 136 ∨ v 19 ∨ v 5 ∨ v 137 ∨ v 547 ∨ v 443 ∨ v 411 ∨ v 575 ∨ v 576 ∨ v 548 ∨ v 60 ∨ v 444 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b73 : ¬ v 73 := u4x0 (d10470 v h) b18 b137 b136
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b413 : ¬ v 413 := u5x0 (d10395 v h) (neg2 b375) b137 b136 b138
  have b335 : ¬ v 335 := u3x1 h.g23.c2066 (neg2 b375) b5
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b445 : v 445 := u4x1 (d10342 v h) b335 b443 b444
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b550 : ¬ v 550 := u3x0 h.g32.c2778 (neg2 b329) b18
  have b93 : ¬ v 93 := u8x4 (d11247 v h) (neg2 b329) b19 b443 b575 b576 b444 b18
  have b86 : ¬ v 86 := u6x2 (d10148 v h) b19 (neg2 b287) b548 b547 b550
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  exact u3x3 (d10327 v h) b73 b172 b173

theorem d15198 (v : Nat → Prop) (h : Inputs v) : v 323 ∨ ¬ v 27 ∨ v 9 ∨ v 5 ∨ ¬ v 29 ∨ ¬ v 379 ∨ ¬ v 377 ∨ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : ¬ v 323 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b389 : v 389 := u5x4 (d9716 v h) b59 (neg2 b377) b390 b5
  have b397 : v 397 := u5x3 (d9720 v h) b59 (neg2 b379) b9 b398
  have b43 : v 43 := u2x1 h.g23.c2089 (neg2 b389)
  have b45 : v 45 := u2x1 h.g24.c2111 (neg2 b397)
  exact u4x4 h.g5.c463 (neg2 b27) (neg2 b29) (neg2 b43) (neg2 b45)

theorem d15199 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ v 9 ∨ ¬ v 26 ∨ ¬ v 21 ∨ v 5 ∨ ¬ v 29 ∨ v 137 ∨ v 508 ∨ ¬ v 379 ∨ v 576 ∨ v 548 ∨ ¬ v 377 ∨ ¬ v 81 ∨ v 60 ∨ v 444 ∨ v 33 ∨ v 59 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b547 : ¬ v 547 := u2x0 h.g31.c2749 (neg2 b81)
  have b443 : ¬ v 443 := u2x0 h.g26.c2289 (neg2 b81)
  have b411 : ¬ v 411 := u2x0 h.g24.c2163 (neg2 b81)
  have b575 : ¬ v 575 := u2x0 h.g34.c3046 (neg2 b81)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  have b323 : v 323 := u8x0 (d15198 v h) (neg2 b27) b9 b5 (neg2 b29) (neg2 b379) (neg2 b377) b59
  have b509 : v 509 := u4x2 (d10463 v h) (neg2 b323) b33 b508
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b375 : v 375 := u5x1 (d10590 v h) b9 b373 (neg2 b299) (neg2 b379)
  have b35 : v 35 := u7x1 (d15166 v h) (neg2 b375) b5 b443 b508 b444 b33
  have b136 : v 136 := u14x1 (d15197 v h) (neg2 b375) b19 b5 b137 b547 b443 b411 b575 b576 b548 b60 b444 b18
  have b34 : ¬ v 34 := u4x2 h.g5.c428 (neg2 b26) (neg2 b27) (neg2 b35)
  exact u3x3 h.g8.c757 (neg2 b136) (neg2 b81) b34

theorem d15200 (v : Nat → Prop) (h : Inputs v) : ¬ v 375 ∨ v 27 ∨ ¬ v 26 ∨ v 5 ∨ v 443 ∨ ¬ v 376 ∨ v 63 ∨ v 61 ∨ v 444 ∨ v 33 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b335 : ¬ v 335 := u3x1 h.g23.c2066 (neg2 b375) b5
  have b514 : ¬ v 514 := u2x0 h.g29.c2584 (neg2 b323)
  have b454 : ¬ v 454 := u2x0 h.g26.c2342 b335
  have b445 : v 445 := u4x1 (d10342 v h) b335 b443 b444
  have b513 : v 513 := u4x1 (d9770 v h) b63 b514 b33
  have b453 : v 453 := u5x2 (d9928 v h) b61 (neg2 b376) b18 b454
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b41 : v 41 := u2x1 h.g29.c2582 (neg2 b513)
  have b42 : v 42 := u2x1 h.g26.c2341 (neg2 b453)
  have b477 : ¬ v 477 := u3x0 h.g28.c2437 (neg2 b287) b27
  have b25 : ¬ v 25 := u4x0 h.g5.c449 (neg2 b26) (neg2 b41) (neg2 b42)
  exact u4x4 (d10446 v h) b25 (neg2 b323) b477 b476

theorem d15201 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 5 ∨ ¬ v 29 ∨ ¬ v 2 ∨ v 137 ∨ v 576 ∨ v 548 ∨ v 63 ∨ v 61 ∨ v 60 ∨ v 75 ∨ v 444 ∨ v 33 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b21 : v 21 := u6x1 (d15168 v h) b5 b508 b75 b444 b33
  have b81 : v 81 := u2x1 h.g13.c1141 b75
  have b443 : ¬ v 443 := u2x0 h.g26.c2289 (neg2 b81)
  have b475 : ¬ v 475 := u2x0 h.g27.c2415 (neg2 b81)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b27 : ¬ v 27 := u18x0 (d15199 v h) b9 (neg2 b26) (neg2 b21) b5 (neg2 b29) b137 b508 (neg2 b379) b576 b548 (neg2 b377) (neg2 b81) b60 b444 b33 b59 b18
  have b375 : ¬ v 375 := u12x0 (d15200 v h) b27 (neg2 b26) b5 b443 (neg2 b376) b63 b61 b444 b33 b18 b476
  have b374 : v 374 := u3x1 (d8150 v h) b75 b375
  have b299 : ¬ v 299 := u5x3 (d10590 v h) b9 b375 b373 (neg2 b379)
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b287 : ¬ v 287 := u3x1 h.g23.c2058 (neg2 b374) b5
  have b513 : ¬ v 513 := u2x0 h.g29.c2580 b299
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b453 : ¬ v 453 := u2x0 h.g26.c2339 b287
  have b514 : v 514 := u4x2 (d9770 v h) b63 b513 b33
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b454 : v 454 := u5x4 (d9928 v h) b61 (neg2 b376) b453 b18
  have b49 : v 49 := u2x1 h.g29.c2585 (neg2 b514)
  have b477 : v 477 := u5x2 (d10366 v h) (neg2 b335) b27 b476 b475
  have b50 : v 50 := u2x1 h.g26.c2344 (neg2 b454)
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  exact u4x4 h.g5.c477 (neg2 b25) (neg2 b26) (neg2 b49) (neg2 b50)

theorem d15202 (v : Nat → Prop) (h : Inputs v) : ¬ v 375 ∨ v 19 ∨ ¬ v 27 ∨ v 26 ∨ v 5 ∨ v 137 ∨ v 68 ∨ v 444 ∨ v 33 ∨ v 18 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b75 : ¬ v 75 := u5x1 (d10407 v h) b33 b68 b69 b70
  have b81 : v 81 := u2x1 h.g13.c1141 b75
  have b547 : ¬ v 547 := u2x0 h.g31.c2749 (neg2 b81)
  have b443 : ¬ v 443 := u2x0 h.g26.c2289 (neg2 b81)
  have b411 : ¬ v 411 := u2x0 h.g24.c2163 (neg2 b81)
  have b575 : ¬ v 575 := u2x0 h.g34.c3046 (neg2 b81)
  have b63 : ¬ v 63 := u4x0 (d10549 v h) b68 b69 b70
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b65 : ¬ v 65 := u4x0 (d10399 v h) b68 b69 b70
  have b576 : ¬ v 576 := u2x0 h.g35.c3056 b65
  have b64 : ¬ v 64 := u4x0 (d10397 v h) b68 b69 b70
  have b548 : ¬ v 548 := u2x0 h.g32.c2759 b64
  have b60 : ¬ v 60 := u4x0 (d10398 v h) b68 b69 b70
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b136 : v 136 := u14x1 (d15197 v h) (neg2 b375) b19 b5 b137 b547 b443 b411 b575 b576 b548 b60 b444 b18
  have b509 : v 509 := u4x2 (d10463 v h) (neg2 b323) b33 b508
  have b25 : v 25 := u4x2 (d5136 v h) (neg2 b136) b26 b68
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  exact u10x10 (d15192 v h) b275 (neg2 b25) (neg2 b27) b5 (neg2 b136) b68 b444 b33 b70 b69

theorem d15203 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 29 ∨ v 137 ∨ v 68 ∨ v 444 ∨ v 10 ∨ v 33 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b60 : ¬ v 60 := u4x0 (d10398 v h) b68 b69 b70
  have b63 : ¬ v 63 := u4x0 (d10549 v h) b68 b69 b70
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b2 : v 2 := u7x0 (d15182 v h) b508 (neg2 b379) b60 b10 b33 b373
  have b75 : ¬ v 75 := u5x1 (d10407 v h) b33 b68 b69 b70
  have b81 : v 81 := u2x1 h.g13.c1141 b75
  have b475 : ¬ v 475 := u2x0 h.g27.c2415 (neg2 b81)
  have b411 : ¬ v 411 := u2x0 h.g24.c2163 (neg2 b81)
  have b65 : ¬ v 65 := u4x0 (d10399 v h) b68 b69 b70
  have b576 : ¬ v 576 := u2x0 h.g35.c3056 b65
  have b64 : ¬ v 64 := u4x0 (d10397 v h) b68 b69 b70
  have b548 : ¬ v 548 := u2x0 h.g32.c2759 b64
  have b61 : ¬ v 61 := u4x0 (d10402 v h) b68 b69 b70
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b21 : v 21 := u6x1 (d15168 v h) b5 b508 b75 b444 b33
  have b26 : ¬ v 26 := u16x0 (d15201 v h) b5 (neg2 b29) (neg2 b2) b137 b576 b548 b63 b61 b60 b75 b444 b33 b59 b18 b476
  have b27 : v 27 := u8x2 (d14688 v h) b26 b411 b18 b476 b444 b475 b60
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  have b375 : ¬ v 375 := u11x0 (d15202 v h) b19 (neg2 b27) b26 b5 b137 b68 b444 b33 b18 b69
  have b374 : v 374 := u3x1 (d8150 v h) b75 b375
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b509 : ¬ v 509 := u3x0 h.g29.c2561 (neg2 b275) b33
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b430 : ¬ v 430 := u2x0 h.g25.c2239 (neg2 b347)
  have b389 : v 389 := u5x4 (d9716 v h) b59 (neg2 b377) b390 b5
  have b429 : v 429 := u5x4 (d9912 v h) b60 (neg2 b379) b10 b430
  have b43 : v 43 := u2x1 h.g23.c2089 (neg2 b389)
  have b45 : v 45 := u2x1 h.g25.c2237 (neg2 b429)
  exact u4x4 h.g5.c463 (neg2 b27) (neg2 b29) (neg2 b43) (neg2 b45)

theorem d15204 (v : Nat → Prop) (h : Inputs v) : ¬ v 299 ∨ v 9 ∨ ¬ v 27 ∨ ¬ v 29 ∨ v 443 ∨ ¬ v 379 ∨ ¬ v 377 ∨ v 60 ∨ v 6 ∨ v 444 ∨ v 10 ∨ v 59 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b397 : ¬ v 397 := u2x0 h.g23.c2110 (neg2 b299)
  have b429 : ¬ v 429 := u2x0 h.g25.c2236 (neg2 b299)
  have b398 : v 398 := u5x4 (d9720 v h) b59 (neg2 b379) b9 b397
  have b430 : v 430 := u5x3 (d9912 v h) b60 (neg2 b379) b10 b429
  have b53 : v 53 := u2x1 h.g24.c2114 (neg2 b398)
  have b329 : v 329 := u2x1 h.g25.c2238 (neg2 b430)
  have b51 : ¬ v 51 := u4x2 h.g5.c491 (neg2 b27) (neg2 b29) (neg2 b53)
  have b281 : ¬ v 281 := u5x4 (d5657 v h) b18 b444 b443 (neg2 b329)
  have b422 : ¬ v 422 := u2x0 h.g25.c2218 b51
  have b421 : ¬ v 421 := u2x0 h.g25.c2213 b281
  exact u5x5 (d9904 v h) b60 (neg2 b377) b6 b422 b421

theorem d15205 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 5 ∨ ¬ v 29 ∨ v 443 ∨ v 508 ∨ ¬ v 379 ∨ ¬ v 377 ∨ v 60 ∨ v 6 ∨ v 444 ∨ v 10 ∨ v 33 ∨ v 59 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b299 : ¬ v 299 := u13x0 (d15204 v h) b9 (neg2 b27) (neg2 b29) b443 (neg2 b379) (neg2 b377) b60 b6 b444 b10 b59 b18
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b430 : ¬ v 430 := u2x0 h.g25.c2239 (neg2 b347)
  have b397 : v 397 := u5x3 (d9720 v h) b59 (neg2 b379) b9 b398
  have b429 : v 429 := u5x4 (d9912 v h) b60 (neg2 b379) b10 b430
  have b45 : v 45 := u2x1 h.g24.c2111 (neg2 b397)
  have b281 : v 281 := u2x1 h.g25.c2235 (neg2 b429)
  have b43 : ¬ v 43 := u4x2 h.g5.c463 (neg2 b27) (neg2 b29) (neg2 b45)
  have b329 : ¬ v 329 := u5x3 (d5657 v h) b18 b444 b443 (neg2 b281)
  have b421 : ¬ v 421 := u2x0 h.g25.c2215 b43
  have b422 : ¬ v 422 := u2x0 h.g25.c2216 b329
  exact u5x5 (d9904 v h) b60 (neg2 b377) b6 b422 b421

theorem d15206 (v : Nat → Prop) (h : Inputs v) : ¬ v 299 ∨ v 9 ∨ v 27 ∨ ¬ v 5 ∨ ¬ v 2 ∨ v 443 ∨ v 475 ∨ v 411 ∨ ¬ v 379 ∨ v 60 ∨ v 444 ∨ v 10 ∨ v 373 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b429 : ¬ v 429 := u2x0 h.g25.c2236 (neg2 b299)
  have b413 : ¬ v 413 := u3x0 h.g24.c2186 (neg2 b299) b10
  have b375 : v 375 := u5x1 (d10590 v h) b9 b373 (neg2 b299) (neg2 b379)
  have b430 : v 430 := u5x3 (d9912 v h) b60 (neg2 b379) b10 b429
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b329 : v 329 := u2x1 h.g25.c2238 (neg2 b430)
  have b3 : v 3 := u3x2 h.g25.c2191 (neg2 b414) (neg2 b323)
  have b445 : v 445 := u5x2 (d10344 v h) (neg2 b329) b18 b443 b444
  have b8 : ¬ v 8 := u6x2 (d6855 v h) b10 b27 (neg2 b5) (neg2 b3) (neg2 b2)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b341 : ¬ v 341 := u3x1 h.g25.c2193 (neg2 b414) b8
  have b477 : ¬ v 477 := u3x0 h.g28.c2437 (neg2 b287) b27
  exact u4x4 (d10359 v h) b341 b477 b476 b475

theorem d15207 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ v 6 ∨ v 444 ∨ v 4 ∨ v 10 ∨ v 33 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b75 : ¬ v 75 := u5x1 (d10407 v h) b33 b68 b69 b70
  have b60 : ¬ v 60 := u4x0 (d10398 v h) b68 b69 b70
  have b61 : ¬ v 61 := u4x0 (d10402 v h) b68 b69 b70
  have b64 : ¬ v 64 := u4x0 (d10397 v h) b68 b69 b70
  have b63 : ¬ v 63 := u4x0 (d10549 v h) b68 b69 b70
  have b81 : v 81 := u2x1 h.g13.c1141 b75
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b544 : ¬ v 544 := u2x0 h.g31.c2718 b64
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b411 : ¬ v 411 := u2x0 h.g24.c2163 (neg2 b81)
  have b475 : ¬ v 475 := u2x0 h.g27.c2415 (neg2 b81)
  have b443 : ¬ v 443 := u2x0 h.g26.c2289 (neg2 b81)
  have b85 : ¬ v 85 := u8x5 (d14960 v h) b6 (neg2 b377) b4 b444 b544 b18 b60
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b2 : v 2 := u7x0 (d15182 v h) b508 (neg2 b379) b60 b10 b33 b373
  have b29 : v 29 := u10x0 (d15196 v h) b137 b68 b6 b444 b10 b33 b18 b69 b476
  have b5 : v 5 := u10x0 (d15203 v h) (neg2 b29) b137 b68 b444 b10 b33 b18 b69 b476
  have b27 : ¬ v 27 := u14x0 (d15205 v h) (neg2 b5) (neg2 b29) b443 b508 (neg2 b379) (neg2 b377) b60 b6 b444 b10 b33 b59 b18
  have b26 : v 26 := u8x0 (d14688 v h) b411 b27 b18 b476 b444 b475 b60
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b299 : ¬ v 299 := u15x0 (d15206 v h) b9 b27 (neg2 b5) (neg2 b2) b443 b475 b411 (neg2 b379) b60 b444 b10 b373 b18 b476
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b430 : ¬ v 430 := u2x0 h.g25.c2239 (neg2 b347)
  have b414 : ¬ v 414 := u3x0 h.g25.c2194 (neg2 b347) b10
  have b374 : v 374 := u3x1 (d8150 v h) b75 b375
  have b429 : v 429 := u5x4 (d9912 v h) b60 (neg2 b379) b10 b430
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b281 : v 281 := u2x1 h.g25.c2235 (neg2 b429)
  have b3 : v 3 := u3x2 h.g24.c2183 (neg2 b413) (neg2 b275)
  have b445 : ¬ v 445 := u3x0 h.g26.c2310 (neg2 b281) b18
  have b8 : ¬ v 8 := u6x2 (d6855 v h) b10 b27 (neg2 b5) (neg2 b3) (neg2 b2)
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b293 : ¬ v 293 := u3x1 h.g24.c2185 (neg2 b413) b8
  have b477 : v 477 := u5x2 (d10366 v h) (neg2 b335) b27 b476 b475
  exact u2x2 h.g28.c2434 (neg2 b477) b293

theorem d15208 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ ¬ v 26 ∨ v 29 ∨ v 5 ∨ v 63 ∨ v 508 ∨ ¬ v 58 ∨ v 33 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b375 : ¬ v 375 := u10x0 (d15186 v h) (neg2 b26) b5 b29 (neg2 b376) b63 b61 b33 b18 b476
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b287 : ¬ v 287 := u3x1 h.g23.c2058 (neg2 b374) b5
  have b513 : ¬ v 513 := u2x0 h.g29.c2581 (neg2 b275)
  have b509 : ¬ v 509 := u3x0 h.g29.c2561 (neg2 b275) b33
  have b453 : ¬ v 453 := u2x0 h.g26.c2339 b287
  have b514 : v 514 := u4x2 (d9770 v h) b63 b513 b33
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b454 : v 454 := u5x4 (d9928 v h) b61 (neg2 b376) b453 b18
  have b49 : v 49 := u2x1 h.g29.c2585 (neg2 b514)
  have b477 : v 477 := u5x2 (d10362 v h) (neg2 b347) b29 b476 b475
  have b50 : v 50 := u2x1 h.g26.c2344 (neg2 b454)
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  exact u4x4 h.g5.c477 (neg2 b25) (neg2 b26) (neg2 b49) (neg2 b50)

theorem d15209 (v : Nat → Prop) (h : Inputs v) : ¬ v 509 ∨ ¬ v 26 ∨ ¬ v 27 ∨ v 29 ∨ v 5 ∨ v 63 ∨ v 508 ∨ ¬ v 58 ∨ v 444 ∨ v 33 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b477 : ¬ v 477 := u3x0 h.g28.c2438 (neg2 b299) b29
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b347 : ¬ v 347 := u5x0 (d10362 v h) b29 b477 b476 b475
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b514 : ¬ v 514 := u2x0 h.g29.c2583 b347
  have b518 : ¬ v 518 := u2x0 h.g30.c2594 b347
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b35 : v 35 := u7x1 (d15166 v h) (neg2 b375) b5 b443 b508 b444 b33
  have b513 : v 513 := u4x1 (d9770 v h) b63 b514 b33
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b34 : ¬ v 34 := u4x2 h.g5.c428 (neg2 b26) (neg2 b27) (neg2 b35)
  have b41 : v 41 := u2x1 h.g29.c2582 (neg2 b513)
  have b42 : ¬ v 42 := u4x3 h.g5.c449 (neg2 b25) (neg2 b26) (neg2 b41)
  have b517 : v 517 := u5x3 (d9976 v h) b63 (neg2 b376) b34 b518
  exact u2x2 h.g29.c2593 (neg2 b517) b42

theorem d15210 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 27 ∨ v 29 ∨ v 5 ∨ v 63 ∨ v 508 ∨ ¬ v 58 ∨ v 444 ∨ v 33 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b509 : ¬ v 509 := u11x0 (d15209 v h) (neg2 b26) (neg2 b27) b29 b5 b63 b508 (neg2 b58) b444 b33 b476
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b477 : v 477 := u5x2 (d10362 v h) (neg2 b347) b29 b476 b475
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b299 : ¬ v 299 := u3x1 h.g28.c2438 (neg2 b477) b29
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b287 : ¬ v 287 := u3x1 h.g23.c2058 (neg2 b374) b5
  have b513 : ¬ v 513 := u2x0 h.g29.c2580 b299
  have b517 : ¬ v 517 := u2x0 h.g29.c2591 b299
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b514 : v 514 := u4x2 (d9770 v h) b63 b513 b33
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b49 : v 49 := u2x1 h.g29.c2585 (neg2 b514)
  have b35 : v 35 := u5x0 (d10121 v h) (neg2 b335) b509 b508 b507
  have b50 : ¬ v 50 := u4x3 h.g5.c477 (neg2 b25) (neg2 b26) (neg2 b49)
  have b34 : ¬ v 34 := u4x2 h.g5.c428 (neg2 b26) (neg2 b27) (neg2 b35)
  have b518 : ¬ v 518 := u2x0 h.g30.c2596 b50
  exact u5x5 (d9976 v h) b63 (neg2 b376) b34 b517 b518

theorem d15211 (v : Nat → Prop) (h : Inputs v) : ¬ v 299 ∨ v 26 ∨ v 29 ∨ v 60 ∨ ¬ v 58 ∨ v 10 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b429 : ¬ v 429 := u2x0 h.g25.c2236 (neg2 b299)
  have b477 : ¬ v 477 := u3x0 h.g28.c2438 (neg2 b299) b29
  have b430 : v 430 := u5x3 (d9912 v h) b60 (neg2 b379) b10 b429
  have b329 : ¬ v 329 := u5x1 (d10361 v h) b26 b477 b476 b475
  exact u2x2 h.g25.c2238 (neg2 b430) b329

theorem d15212 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 29 ∨ v 60 ∨ v 508 ∨ ¬ v 58 ∨ v 10 ∨ v 507 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b299 : ¬ v 299 := u7x0 (d15211 v h) b26 b29 b60 (neg2 b58) b10 b476
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b430 : ¬ v 430 := u2x0 h.g25.c2239 (neg2 b347)
  have b477 : v 477 := u5x2 (d10362 v h) (neg2 b347) b29 b476 b475
  have b429 : v 429 := u5x4 (d9912 v h) b60 (neg2 b379) b10 b430
  have b281 : ¬ v 281 := u3x1 h.g28.c2436 (neg2 b477) b26
  exact u2x2 h.g25.c2235 (neg2 b429) b281

theorem d15213 (v : Nat → Prop) (h : Inputs v) : ¬ v 509 ∨ v 207 ∨ v 580 ∨ ¬ v 26 ∨ v 29 ∨ ¬ v 2 ∨ v 63 ∨ ¬ v 68 ∨ v 33 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inl z))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b81 : ¬ v 81 := u3x1 h.g7.c619 (neg2 b68) b33
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b477 : ¬ v 477 := u3x0 h.g28.c2438 (neg2 b299) b29
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b208 : v 208 := u7x4 (d10375 v h) b477 b476 b475 (neg2 b509) b207 b206
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b7 : v 7 := u3x2 h.g23.c2067 (neg2 b375) (neg2 b341)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b28 : ¬ v 28 := u4x3 h.g0.c65 (neg2 b2) (neg2 b7) (neg2 b26)
  exact u9x9 (d5713 v h) b507 (neg2 b94) b579 b475 b580 b476 b63 b28 b29

theorem d15214 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ ¬ v 2 ∨ v 60 ∨ v 5 ∨ v 63 ∨ v 508 ∨ ¬ v 68 ∨ v 444 ∨ v 10 ∨ v 33 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b81 : ¬ v 81 := u3x1 h.g7.c619 (neg2 b68) b33
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b26 : v 26 := u8x0 (d15212 v h) b29 b60 b508 (neg2 b58) b10 b507 b476
  have b61 : v 61 := u10x0 (d15208 v h) (neg2 b26) b29 b5 b63 b508 (neg2 b58) b33 b18 b476
  have b27 : ¬ v 27 := u10x1 (d15210 v h) (neg2 b26) b29 b5 b63 b508 (neg2 b58) b444 b33 b476
  have b74 : v 74 := u2x0 h.g11.c1006 (neg2 b61)
  have b580 : ¬ v 580 := u3x0 h.g35.c3101 (neg2 b61) b27
  have b608 : ¬ v 608 := u3x0 h.g38.c3398 (neg2 b61) b27
  have b207 : ¬ v 207 := u3x0 (d9049 v h) b27 (neg2 b74)
  have b509 : ¬ v 509 := u10x0 (d15213 v h) b207 b580 (neg2 b26) b29 (neg2 b2) b63 (neg2 b68) b33 b476
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b477 : v 477 := u5x2 (d10362 v h) (neg2 b347) b29 b476 b475
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b287 : ¬ v 287 := u3x1 h.g28.c2437 (neg2 b477) b27
  have b7 : v 7 := u3x2 h.g23.c2059 (neg2 b374) (neg2 b293)
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b28 : ¬ v 28 := u4x3 h.g0.c65 (neg2 b2) (neg2 b7) (neg2 b26)
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b101 : ¬ v 101 := u8x7 (d12010 v h) (neg2 b335) b27 b476 b608 b475 b607 b28
  have b94 : ¬ v 94 := u9x1 (d5713 v h) b507 b579 b475 b580 b476 b63 b28 b29
  have b208 : v 208 := u4x1 (d10309 v h) b101 b207 b206
  exact u2x2 h.g12.c1043 (neg2 b208) b94

theorem d15215 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 29 ∨ v 60 ∨ ¬ v 58 ∨ v 6 ∨ v 444 ∨ v 10 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b281 : v 281 := u7x0 (d14989 v h) (neg2 b58) (neg2 b27) b6 (neg2 b29) b10 b60
  have b329 : ¬ v 329 := u5x3 (d5657 v h) b18 b444 b443 (neg2 b281)
  have b422 : ¬ v 422 := u2x0 h.g25.c2216 b329
  have b430 : ¬ v 430 := u2x0 h.g25.c2238 b329
  have b421 : v 421 := u5x4 (d9904 v h) b60 (neg2 b377) b6 b422
  have b429 : v 429 := u5x4 (d9912 v h) b60 (neg2 b379) b10 b430
  have b43 : v 43 := u2x1 h.g25.c2215 (neg2 b421)
  have b45 : v 45 := u2x1 h.g25.c2237 (neg2 b429)
  exact u4x4 h.g5.c463 (neg2 b27) (neg2 b29) (neg2 b43) (neg2 b45)

theorem d15216 (v : Nat → Prop) (h : Inputs v) : ¬ v 509 ∨ v 9 ∨ v 27 ∨ v 60 ∨ v 5 ∨ v 63 ∨ ¬ v 68 ∨ v 444 ∨ v 10 ∨ v 33 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b26 : v 26 := u8x0 (d14688 v h) b411 b27 b18 b476 b444 b475 b60
  have b81 : ¬ v 81 := u3x1 h.g7.c619 (neg2 b68) b33
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b397 : ¬ v 397 := u2x0 h.g23.c2110 (neg2 b299)
  have b429 : ¬ v 429 := u2x0 h.g25.c2236 (neg2 b299)
  have b375 : v 375 := u5x1 (d10590 v h) b9 b373 (neg2 b299) (neg2 b379)
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b398 : v 398 := u5x4 (d9720 v h) b59 (neg2 b379) b9 b397
  have b430 : v 430 := u5x3 (d9912 v h) b60 (neg2 b379) b10 b429
  have b335 : ¬ v 335 := u3x1 h.g23.c2066 (neg2 b375) b5
  have b61 : v 61 := u12x7 (d15200 v h) (neg2 b375) b27 (neg2 b26) b5 b443 (neg2 b376) b63 b444 b33 b18 b476
  have b390 : v 390 := u5x2 (d9716 v h) b59 (neg2 b377) b5 b389
  have b53 : v 53 := u2x1 h.g24.c2114 (neg2 b398)
  have b329 : v 329 := u2x1 h.g25.c2238 (neg2 b430)
  have b445 : v 445 := u4x1 (d10342 v h) b335 b443 b444
  have b51 : v 51 := u2x1 h.g23.c2092 (neg2 b390)
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b550 : ¬ v 550 := u3x0 h.g32.c2778 (neg2 b329) b18
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b21 : v 21 := u3x2 h.g26.c2312 (neg2 b445) (neg2 b299)
  have b19 : ¬ v 19 := u4x0 h.g4.c407 (neg2 b21) (neg2 b51) (neg2 b53)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b548 : ¬ v 548 := u3x0 h.g32.c2763 (neg2 b61) b19
  exact u9x9 (d10629 v h) (neg2 b287) b576 b575 b550 b578 b19 (neg2 b75) b548 b547

theorem d15217 (v : Nat → Prop) (h : Inputs v) : v 60 ∨ v 5 ∨ v 63 ∨ v 508 ∨ ¬ v 68 ∨ v 6 ∨ v 444 ∨ v 10 ∨ v 33 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : ¬ v 60 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b2 : v 2 := u7x0 (d15182 v h) b508 (neg2 b379) b60 b10 b33 b373
  have b29 : v 29 := u12x0 (d15214 v h) (neg2 b2) b60 b5 b63 b508 (neg2 b68) b444 b10 b33 b18 b476
  have b27 : ¬ v 27 := u8x0 (d15215 v h) (neg2 b29) b60 (neg2 b58) b6 b444 b10 b18
  have b26 : v 26 := u8x0 (d14688 v h) b411 b27 b18 b476 b444 b475 b60
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b509 : ¬ v 509 := u13x0 (d15216 v h) b9 b27 b60 b5 b63 (neg2 b68) b444 b10 b33 b59 b18 b476
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b414 : ¬ v 414 := u3x0 h.g25.c2194 (neg2 b347) b10
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b299 : ¬ v 299 := u5x3 (d10590 v h) b9 b375 b373 (neg2 b379)
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b287 : ¬ v 287 := u3x1 h.g23.c2058 (neg2 b374) b5
  have b513 : ¬ v 513 := u2x0 h.g29.c2580 b299
  have b517 : ¬ v 517 := u2x0 h.g29.c2591 b299
  have b525 : ¬ v 525 := u2x0 h.g30.c2613 b299
  have b3 : v 3 := u3x2 h.g24.c2183 (neg2 b413) (neg2 b275)
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b514 : v 514 := u4x2 (d9770 v h) b63 b513 b33
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b49 : v 49 := u2x1 h.g29.c2585 (neg2 b514)
  have b477 : v 477 := u5x2 (d10366 v h) (neg2 b335) b27 b476 b475
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  have b7 : v 7 := u3x2 h.g23.c2059 (neg2 b374) (neg2 b293)
  have b8 : v 8 := u3x2 h.g24.c2185 (neg2 b413) (neg2 b293)
  have b50 : ¬ v 50 := u4x3 h.g5.c477 (neg2 b25) (neg2 b26) (neg2 b49)
  have b52 : ¬ v 52 := u4x3 h.g3.c283 (neg2 b3) (neg2 b8) (neg2 b49)
  have b518 : ¬ v 518 := u2x0 h.g30.c2596 b50
  have b526 : ¬ v 526 := u2x0 h.g30.c2618 b52
  have b34 : v 34 := u5x2 (d9976 v h) b63 (neg2 b376) b517 b518
  have b36 : v 36 := u5x2 (d9984 v h) b63 (neg2 b378) b526 b525
  exact u4x4 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b34) (neg2 b36)

theorem d15218 (v : Nat → Prop) (h : Inputs v) : ¬ v 509 ∨ v 580 ∨ v 29 ∨ v 207 ∨ ¬ v 85 ∨ v 544 ∨ v 63 ∨ ¬ v 68 ∨ v 10 ∨ v 33 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b81 : ¬ v 81 := u3x1 h.g7.c619 (neg2 b68) b33
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b477 : ¬ v 477 := u3x0 h.g28.c2438 (neg2 b299) b29
  have b546 : v 546 := u6x2 (d10139 v h) b10 (neg2 b299) b544 b543 (neg2 b85)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b208 : v 208 := u7x4 (d10375 v h) b477 b476 b475 (neg2 b509) b207 b206
  have b353 : v 353 := u2x1 h.g31.c2735 (neg2 b546)
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b7 : v 7 := u3x2 h.g23.c2067 (neg2 b375) (neg2 b341)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b30 : v 30 := u5x0 (d10365 v h) (neg2 b353) b477 b476 b475
  have b11 : v 11 := u3x2 h.g23.c2069 (neg2 b375) (neg2 b353)
  have b28 : v 28 := u9x7 (d5713 v h) b507 (neg2 b94) b579 b475 b580 b476 b63 b29
  exact u4x4 h.g0.c76 (neg2 b7) (neg2 b11) (neg2 b28) (neg2 b30)

theorem d15219 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 29 ∨ v 414 ∨ v 544 ∨ ¬ v 60 ∨ v 63 ∨ v 508 ∨ ¬ v 68 ∨ v 6 ∨ v 444 ∨ v 10 ∨ v 33 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b81 : ¬ v 81 := u3x1 h.g7.c619 (neg2 b68) b33
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b580 : ¬ v 580 := u3x0 h.g35.c3100 (neg2 b60) b26
  have b509 : ¬ v 509 := u11x0 (d15218 v h) b580 b29 b207 (neg2 b85) b544 b63 (neg2 b68) b10 b33 b476
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b477 : v 477 := u5x2 (d10362 v h) (neg2 b347) b29 b476 b475
  have b546 : ¬ v 546 := u3x0 h.g31.c2740 (neg2 b347) b10
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b281 : ¬ v 281 := u3x1 h.g28.c2436 (neg2 b477) b26
  have b287 : ¬ v 287 := u6x1 (d10141 v h) b6 b546 b544 b543 (neg2 b85)
  have b305 : v 305 := u5x0 (d10135 v h) b546 b544 b543 (neg2 b85)
  have b7 : v 7 := u3x2 h.g23.c2059 (neg2 b374) (neg2 b293)
  have b8 : v 8 := u6x0 (d13319 v h) b544 b546 (neg2 b293) (neg2 b378) (neg2 b85)
  have b20 : v 20 := u11x9 (d12765 v h) b576 b444 (neg2 b293) b508 b476 (neg2 b378) b509 b475 b507 (neg2 b93)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b11 : v 11 := u3x2 h.g23.c2061 (neg2 b374) (neg2 b305)
  have b208 : ¬ v 208 := u6x4 (d10351 v h) b445 b443 b444 (neg2 b477) (neg2 b173)
  have b22 : ¬ v 22 := u4x3 h.g0.c48 (neg2 b7) (neg2 b11) (neg2 b20)
  have b12 : ¬ v 12 := u4x3 h.g0.c20 (neg2 b7) (neg2 b11) (neg2 b8)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  exact u7x7 (d8264 v h) b18 b414 b243 b147 b10 b413 b12

theorem d15220 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ ¬ v 60 ∨ v 5 ∨ v 63 ∨ v 508 ∨ ¬ v 68 ∨ v 6 ∨ v 444 ∨ v 4 ∨ v 10 ∨ v 33 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b329 : ¬ v 329 := u9x0 (d8351 v h) b544 b6 b444 b443 b4 b543 (neg2 b85) b18
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b26 : v 26 := u14x0 (d15219 v h) b29 b414 b544 (neg2 b60) b63 b508 (neg2 b68) b6 b444 b10 b33 b18 b476
  have b61 : v 61 := u10x0 (d15208 v h) (neg2 b26) b29 b5 b63 b508 (neg2 b58) b33 b18 b476
  have b27 : ¬ v 27 := u10x1 (d15210 v h) (neg2 b26) b29 b5 b63 b508 (neg2 b58) b444 b33 b476
  have b580 : ¬ v 580 := u3x0 h.g35.c3101 (neg2 b61) b27
  have b413 : v 413 := u5x3 (d10427 v h) (neg2 b61) b6 b414 b411
  have b509 : ¬ v 509 := u11x0 (d15218 v h) b580 b29 b207 (neg2 b85) b544 b63 (neg2 b68) b10 b33 b476
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b546 : v 546 := u6x2 (d10140 v h) (neg2 b281) b4 b544 b543 (neg2 b85)
  exact u3x3 h.g31.c2740 (neg2 b546) (neg2 b347) b10

theorem d15221 (v : Nat → Prop) (h : Inputs v) : ¬ v 509 ∨ ¬ v 26 ∨ ¬ v 27 ∨ ¬ v 29 ∨ ¬ v 60 ∨ v 5 ∨ v 508 ∨ ¬ v 68 ∨ v 444 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b81 : ¬ v 81 := u3x1 h.g7.c619 (neg2 b68) b33
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b583 : ¬ v 583 := u2x0 (d8439 v h) b33
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b35 : v 35 := u7x1 (d15166 v h) (neg2 b375) b5 b443 b508 b444 b33
  have b586 : ¬ v 586 := u3x0 h.g36.c3156 (neg2 b323) b33
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  have b37 : ¬ v 37 := u4x3 h.g5.c435 (neg2 b27) (neg2 b29) (neg2 b35)
  have b34 : ¬ v 34 := u4x2 h.g5.c428 (neg2 b26) (neg2 b27) (neg2 b35)
  have b584 : ¬ v 584 := u3x0 h.g36.c3141 (neg2 b60) b34
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b95 : ¬ v 95 := u6x3 (d10219 v h) b37 (neg2 b299) b586 b584 b583
  have b102 : ¬ v 102 := u5x4 (d10275 v h) b37 (neg2 b299) b614 b612
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  exact u4x4 (d10000 v h) b102 b243 b242 b241

theorem d15222 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 27 ∨ ¬ v 29 ∨ ¬ v 60 ∨ v 5 ∨ v 508 ∨ ¬ v 68 ∨ v 444 ∨ v 33 ∨ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b509 : ¬ v 509 := u10x0 (d15221 v h) (neg2 b26) (neg2 b27) (neg2 b29) (neg2 b60) b5 b508 (neg2 b68) b444 b33
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b9 : v 9 := u8x2 (d15198 v h) b323 (neg2 b27) b5 (neg2 b29) (neg2 b379) (neg2 b377) b59
  have b389 : v 389 := u5x4 (d9716 v h) b59 (neg2 b377) b390 b5
  have b2 : ¬ v 2 := u4x0 h.g0.c66 (neg2 b9) (neg2 b26) (neg2 b29)
  have b43 : v 43 := u2x1 h.g23.c2089 (neg2 b389)
  have b385 : v 385 := u5x2 (d9715 v h) (neg2 b60) (neg2 b376) b386 b2
  have b42 : ¬ v 42 := u4x2 h.g5.c456 (neg2 b26) (neg2 b27) (neg2 b43)
  exact u2x2 h.g23.c2078 (neg2 b385) b42

theorem d15223 (v : Nat → Prop) (h : Inputs v) : ¬ v 299 ∨ v 26 ∨ ¬ v 27 ∨ ¬ v 29 ∨ v 153 ∨ v 414 ∨ ¬ v 93 ∨ ¬ v 85 ∨ v 544 ∨ v 288 ∨ ¬ v 74 ∨ ¬ v 73 ∨ v 289 ∨ v 543 ∨ ¬ v 379 ∨ v 443 ∨ v 411 ∨ v 6 ∨ v 444 ∨ v 10 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b288 : ¬ v 288 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b461 : ¬ v 461 := u2x0 h.g27.c2362 (neg2 b299)
  have b413 : ¬ v 413 := u3x0 h.g24.c2186 (neg2 b299) b10
  have b546 : v 546 := u6x2 (d10139 v h) b10 (neg2 b299) b544 b543 (neg2 b85)
  have b61 : ¬ v 61 := u5x0 (d10427 v h) b6 b414 b413 b411
  have b78 : ¬ v 78 := u3x0 (d8262 v h) b414 b413
  have b335 : ¬ v 335 := u3x1 h.g31.c2738 (neg2 b546) b6
  have b462 : ¬ v 462 := u2x0 h.g27.c2364 b335
  have b445 : v 445 := u4x1 (d10342 v h) b335 b443 b444
  have b21 : v 21 := u5x2 (d9936 v h) b61 (neg2 b379) b461 b462
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  have b99 : v 99 := u10x0 (d13384 v h) b78 b18 b26 (neg2 b21) b148 (neg2 b29) b153 (neg2 b74) (neg2 b73)
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b292 : ¬ v 292 := u3x0 h.g16.c1418 (neg2 b99) b6
  exact u7x7 (d10025 v h) b6 (neg2 b85) b292 b291 b289 b288 (neg2 b287)

theorem d15224 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 29 ∨ v 414 ∨ v 544 ∨ ¬ v 60 ∨ v 5 ∨ v 508 ∨ ¬ v 68 ∨ v 6 ∨ v 444 ∨ v 10 ∨ v 33 ∨ v 59 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b288 : ¬ v 288 := u2x0 h.g16.c1381 (neg2 b60)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b26 : ¬ v 26 := u10x0 (d15222 v h) (neg2 b27) (neg2 b29) (neg2 b60) b5 b508 (neg2 b68) b444 b33 b59
  have b299 : ¬ v 299 := u21x0 (d15223 v h) b26 (neg2 b27) (neg2 b29) b153 b414 (neg2 b93) (neg2 b85) b544 b288 (neg2 b74) (neg2 b73) b289 b543 (neg2 b379) b443 b411 b6 b444 b10 b18
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b9 : v 9 := u8x2 (d15198 v h) b323 (neg2 b27) b5 (neg2 b29) (neg2 b379) (neg2 b377) b59
  have b546 : ¬ v 546 := u3x0 h.g31.c2740 (neg2 b347) b10
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b287 : ¬ v 287 := u6x1 (d10141 v h) b6 b546 b544 b543 (neg2 b85)
  have b305 : v 305 := u5x0 (d10135 v h) b546 b544 b543 (neg2 b85)
  have b21 : v 21 := u7x2 (d15167 v h) (neg2 b374) b5 b443 b508 b444 b33
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b11 : v 11 := u3x2 h.g23.c2061 (neg2 b374) (neg2 b305)
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b22 : ¬ v 22 := u4x3 h.g0.c51 (neg2 b9) (neg2 b11) (neg2 b21)
  have b578 : ¬ v 578 := u3x0 h.g35.c3076 (neg2 b335) b19
  exact u6x6 (d10202 v h) b22 (neg2 b305) b576 b578 b575 (neg2 b93)

theorem d15225 (v : Nat → Prop) (h : Inputs v) : ¬ v 509 ∨ ¬ v 26 ∨ v 27 ∨ v 414 ∨ v 5 ∨ v 63 ∨ ¬ v 58 ∨ v 6 ∨ v 444 ∨ v 10 ∨ v 33 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b413 : ¬ v 413 := u3x0 h.g24.c2186 (neg2 b299) b10
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b61 : ¬ v 61 := u5x0 (d10427 v h) b6 b414 b413 b411
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  exact u12x12 (d15200 v h) (neg2 b375) b27 (neg2 b26) b5 b443 (neg2 b376) b63 b61 b444 b33 b18 b476

theorem d15226 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 27 ∨ v 414 ∨ v 544 ∨ ¬ v 60 ∨ v 5 ∨ v 63 ∨ v 508 ∨ ¬ v 58 ∨ v 6 ∨ v 444 ∨ v 10 ∨ v 33 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b509 : ¬ v 509 := u13x0 (d15225 v h) (neg2 b26) b27 b414 b5 b63 (neg2 b58) b6 b444 b10 b33 b18 b476
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b546 : ¬ v 546 := u3x0 h.g31.c2740 (neg2 b347) b10
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b299 : ¬ v 299 := u6x1 (d10139 v h) b10 b546 b544 b543 (neg2 b85)
  have b287 : ¬ v 287 := u6x1 (d10141 v h) b6 b546 b544 b543 (neg2 b85)
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b513 : ¬ v 513 := u2x0 h.g29.c2580 b299
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b453 : ¬ v 453 := u2x0 h.g26.c2339 b287
  have b514 : v 514 := u4x2 (d9770 v h) b63 b513 b33
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b454 : v 454 := u5x4 (d9929 v h) (neg2 b60) (neg2 b376) b453 b18
  have b49 : v 49 := u2x1 h.g29.c2585 (neg2 b514)
  have b477 : v 477 := u5x2 (d10366 v h) (neg2 b335) b27 b476 b475
  have b50 : v 50 := u2x1 h.g26.c2344 (neg2 b454)
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  exact u4x4 h.g5.c477 (neg2 b25) (neg2 b26) (neg2 b49) (neg2 b50)

theorem d15227 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 63 ∨ v 508 ∨ ¬ v 68 ∨ v 6 ∨ v 444 ∨ v 4 ∨ v 10 ∨ v 33 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b81 : ¬ v 81 := u3x1 h.g7.c619 (neg2 b68) b33
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b60 : v 60 := u12x0 (d15217 v h) b5 b63 b508 (neg2 b68) b6 b444 b10 b33 b59 b18 b476
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b282 : ¬ v 282 := u2x0 h.g15.c1336 (neg2 b60)
  have b330 : ¬ v 330 := u2x0 h.g19.c1708 (neg2 b60)
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b329 : ¬ v 329 := u9x0 (d8351 v h) b544 b6 b444 b443 b4 b543 (neg2 b85) b18
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b29 : v 29 := u13x0 (d15220 v h) (neg2 b60) b5 b63 b508 (neg2 b68) b6 b444 b4 b10 b33 b18 b476
  have b27 : ¬ v 27 := u14x0 (d15224 v h) (neg2 b29) b414 b544 (neg2 b60) b5 b508 (neg2 b68) b6 b444 b10 b33 b59 b18
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b26 : ¬ v 26 := u15x0 (d15226 v h) b27 b414 b544 (neg2 b60) b5 b63 b508 (neg2 b58) b6 b444 b10 b33 b18 b476
  have b78 : ¬ v 78 := u9x1 (d14246 v h) (neg2 b101) b26 b4 (neg2 b85) b333 b285 b330 b282
  have b21 : ¬ v 21 := u10x4 (d13384 v h) b99 b78 b18 b26 b148 (neg2 b29) b153 (neg2 b74) (neg2 b73)
  have b374 : ¬ v 374 := u7x0 (d15167 v h) b5 b21 b443 b508 b444 b33
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b335 : ¬ v 335 := u3x1 h.g23.c2066 (neg2 b375) b5
  have b509 : v 509 := u4x2 (d10463 v h) (neg2 b323) b33 b508
  have b445 : v 445 := u4x1 (d10342 v h) b335 b443 b444
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  exact u3x3 h.g26.c2312 (neg2 b445) (neg2 b299) b21

theorem d15228 (v : Nat → Prop) (h : Inputs v) : v 60 ∨ ¬ v 27 ∨ v 29 ∨ ¬ v 5 ∨ v 508 ∨ ¬ v 58 ∨ v 10 ∨ v 33 ∨ v 373 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : ¬ v 60 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b2 : v 2 := u7x0 (d15182 v h) b508 (neg2 b379) b60 b10 b33 b373
  have b26 : v 26 := u8x0 (d15212 v h) b29 b60 b508 (neg2 b58) b10 b507 b476
  exact u4x4 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26) (neg2 b27)

theorem d15229 (v : Nat → Prop) (h : Inputs v) : ¬ v 509 ∨ ¬ v 85 ∨ v 544 ∨ ¬ v 27 ∨ v 29 ∨ ¬ v 5 ∨ ¬ v 58 ∨ v 10 ∨ v 33 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b477 : ¬ v 477 := u3x0 h.g28.c2438 (neg2 b299) b29
  have b546 : v 546 := u6x2 (d10139 v h) b10 (neg2 b299) b544 b543 (neg2 b85)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b353 : v 353 := u2x1 h.g31.c2735 (neg2 b546)
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b11 : v 11 := u3x2 h.g23.c2069 (neg2 b375) (neg2 b353)
  have b30 : v 30 := u5x0 (d10365 v h) (neg2 b353) b477 b476 b475
  exact u4x4 h.g0.c72 (neg2 b5) (neg2 b11) (neg2 b27) (neg2 b30)

theorem d15230 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ v 29 ∨ ¬ v 5 ∨ v 508 ∨ ¬ v 58 ∨ v 4 ∨ v 10 ∨ v 33 ∨ v 373 ∨ v 138 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b60 : v 60 := u10x0 (d15228 v h) (neg2 b27) b29 (neg2 b5) b508 (neg2 b58) b10 b33 b373 b476
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b509 : ¬ v 509 := u10x0 (d15229 v h) (neg2 b85) b544 (neg2 b27) b29 (neg2 b5) (neg2 b58) b10 b33 b476
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b477 : v 477 := u5x2 (d10362 v h) (neg2 b347) b29 b476 b475
  have b546 : ¬ v 546 := u3x0 h.g31.c2740 (neg2 b347) b10
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b305 : v 305 := u5x0 (d10135 v h) b546 b544 b543 (neg2 b85)
  have b11 : v 11 := u3x2 h.g23.c2061 (neg2 b374) (neg2 b305)
  have b30 : v 30 := u3x2 h.g28.c2439 (neg2 b477) (neg2 b305)
  exact u4x4 h.g0.c72 (neg2 b5) (neg2 b11) (neg2 b27) (neg2 b30)

theorem d15231 (v : Nat → Prop) (h : Inputs v) : ¬ v 509 ∨ ¬ v 2 ∨ v 60 ∨ v 27 ∨ v 29 ∨ ¬ v 5 ∨ ¬ v 58 ∨ v 10 ∨ v 33 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b477 : ¬ v 477 := u3x0 h.g28.c2438 (neg2 b299) b29
  have b413 : ¬ v 413 := u3x0 h.g24.c2186 (neg2 b299) b10
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b8 : v 8 := u3x2 h.g25.c2193 (neg2 b414) (neg2 b341)
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b3 : ¬ v 3 := u6x4 (d6855 v h) b10 b27 (neg2 b8) (neg2 b5) (neg2 b2)
  exact u4x4 (d10605 v h) b3 b413 b60 (neg2 b323)

theorem d15232 (v : Nat → Prop) (h : Inputs v) : v 60 ∨ v 27 ∨ v 29 ∨ ¬ v 5 ∨ v 508 ∨ ¬ v 58 ∨ v 10 ∨ v 33 ∨ v 373 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : ¬ v 60 := fun z => rejected (Or.inl z)
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b2 : v 2 := u7x0 (d15182 v h) b508 (neg2 b379) b60 b10 b33 b373
  have b509 : ¬ v 509 := u10x0 (d15231 v h) (neg2 b2) b60 b27 b29 (neg2 b5) (neg2 b58) b10 b33 b476
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b477 : v 477 := u5x2 (d10362 v h) (neg2 b347) b29 b476 b475
  have b414 : ¬ v 414 := u3x0 h.g25.c2194 (neg2 b347) b10
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b8 : v 8 := u3x2 h.g24.c2185 (neg2 b413) (neg2 b293)
  have b3 : v 3 := u3x2 h.g24.c2183 (neg2 b413) (neg2 b275)
  exact u6x6 (d6855 v h) b10 b27 (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)

theorem d15233 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ ¬ v 5 ∨ v 508 ∨ v 206 ∨ v 242 ∨ ¬ v 58 ∨ v 6 ∨ v 4 ∨ v 10 ∨ v 33 ∨ v 373 ∨ v 138 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b27 : ¬ v 27 := u11x0 (d15230 v h) b29 (neg2 b5) b508 (neg2 b58) b4 b10 b33 b373 b138 b476
  have b60 : v 60 := u10x0 (d15232 v h) b27 b29 (neg2 b5) b508 (neg2 b58) b10 b33 b373 b476
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b207 : ¬ v 207 := u3x0 (d9049 v h) b27 (neg2 b74)
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  exact u4x4 (d10462 v h) (neg2 b101) b29 b243 b242

theorem d15234 (v : Nat → Prop) (h : Inputs v) : ¬ v 509 ∨ v 414 ∨ ¬ v 93 ∨ ¬ v 85 ∨ v 544 ∨ v 576 ∨ ¬ v 27 ∨ ¬ v 29 ∨ ¬ v 5 ∨ v 63 ∨ v 543 ∨ ¬ v 379 ∨ v 443 ∨ v 475 ∨ v 411 ∨ v 575 ∨ ¬ v 380 ∨ v 6 ∨ v 444 ∨ v 10 ∨ v 33 ∨ v 373 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inl z))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b380 : v 380 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b461 : ¬ v 461 := u2x0 h.g27.c2362 (neg2 b299)
  have b413 : ¬ v 413 := u3x0 h.g24.c2186 (neg2 b299) b10
  have b375 : v 375 := u5x1 (d10590 v h) b9 b373 (neg2 b299) (neg2 b379)
  have b546 : v 546 := u6x2 (d10139 v h) b10 (neg2 b299) b544 b543 (neg2 b85)
  have b61 : ¬ v 61 := u5x0 (d10427 v h) b6 b414 b413 b411
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b347 : ¬ v 347 := u3x1 h.g23.c2068 (neg2 b375) b9
  have b353 : v 353 := u2x1 h.g31.c2735 (neg2 b546)
  have b335 : ¬ v 335 := u3x1 h.g31.c2738 (neg2 b546) b6
  have b514 : ¬ v 514 := u2x0 h.g29.c2584 (neg2 b323)
  have b530 : ¬ v 530 := u2x0 h.g30.c2627 b347
  have b11 : v 11 := u3x2 h.g23.c2069 (neg2 b375) (neg2 b353)
  have b462 : ¬ v 462 := u2x0 h.g27.c2364 b335
  have b445 : v 445 := u4x1 (d10342 v h) b335 b443 b444
  have b513 : v 513 := u4x1 (d9770 v h) b63 b514 b33
  have b30 : ¬ v 30 := u4x3 h.g0.c72 (neg2 b5) (neg2 b11) (neg2 b27)
  have b21 : v 21 := u5x2 (d9936 v h) b61 (neg2 b379) b461 b462
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b41 : v 41 := u2x1 h.g29.c2582 (neg2 b513)
  have b477 : v 477 := u5x2 (d10365 v h) b30 (neg2 b353) b476 b475
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  have b35 : v 35 := u3x2 h.g29.c2563 (neg2 b509) (neg2 b287)
  have b578 : v 578 := u7x0 (d13191 v h) (neg2 b445) (neg2 b477) (neg2 b27) b575 (neg2 b93) b576
  have b17 : v 17 := u7x3 (d12003 v h) (neg2 b323) b576 b444 b575 b19 (neg2 b93)
  have b38 : ¬ v 38 := u4x3 h.g1.c100 (neg2 b5) (neg2 b11) (neg2 b35)
  have b22 : v 22 := u3x2 h.g35.c3079 (neg2 b578) (neg2 b353)
  have b529 : v 529 := u5x3 (d9988 v h) b63 (neg2 b380) b38 b530
  have b46 : ¬ v 46 := u4x3 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b41)
  exact u2x2 h.g30.c2626 (neg2 b529) b46

theorem d15235 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 29 ∨ ¬ v 5 ∨ v 63 ∨ v 508 ∨ ¬ v 58 ∨ v 6 ∨ v 444 ∨ v 4 ∨ v 10 ∨ v 33 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b60 : v 60 := u14x7 (d15205 v h) (neg2 b27) (neg2 b5) (neg2 b29) b443 b508 (neg2 b379) (neg2 b377) b6 b444 b10 b33 b59 b18
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b329 : ¬ v 329 := u9x0 (d8351 v h) b544 b6 b444 b443 b4 b543 (neg2 b85) b18
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b509 : ¬ v 509 := u23x0 (d15234 v h) b414 (neg2 b93) (neg2 b85) b544 b576 (neg2 b27) (neg2 b29) (neg2 b5) b63 b543 (neg2 b379) b443 b475 b411 b575 (neg2 b380) b6 b444 b10 b33 b373 b476
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b546 : ¬ v 546 := u3x0 h.g31.c2740 (neg2 b347) b10
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b299 : ¬ v 299 := u5x3 (d10590 v h) b9 b375 b373 (neg2 b379)
  have b287 : ¬ v 287 := u6x1 (d10141 v h) b6 b546 b544 b543 (neg2 b85)
  have b305 : v 305 := u5x0 (d10135 v h) b546 b544 b543 (neg2 b85)
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b513 : ¬ v 513 := u2x0 h.g29.c2580 b299
  have b529 : ¬ v 529 := u2x0 h.g30.c2624 b299
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b11 : v 11 := u3x2 h.g23.c2061 (neg2 b374) (neg2 b305)
  have b514 : v 514 := u4x2 (d9770 v h) b63 b513 b33
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b21 : v 21 := u5x0 (d10345 v h) (neg2 b347) b445 b443 b444
  have b49 : v 49 := u2x1 h.g29.c2585 (neg2 b514)
  have b35 : v 35 := u5x0 (d10121 v h) (neg2 b335) b509 b508 b507
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  have b38 : ¬ v 38 := u4x3 h.g1.c100 (neg2 b5) (neg2 b11) (neg2 b35)
  have b578 : ¬ v 578 := u3x0 h.g35.c3076 (neg2 b335) b19
  have b17 : v 17 := u6x3 (d12004 v h) (neg2 b275) b576 b444 b19 (neg2 b93)
  have b530 : v 530 := u5x4 (d9988 v h) b63 (neg2 b380) b38 b529
  have b22 : v 22 := u6x0 (d10202 v h) (neg2 b305) b576 b578 b575 (neg2 b93)
  have b54 : v 54 := u2x1 h.g30.c2629 (neg2 b530)
  exact u4x4 h.g4.c397 (neg2 b17) (neg2 b22) (neg2 b49) (neg2 b54)

theorem d15236 (v : Nat → Prop) (h : Inputs v) : v 60 ∨ v 27 ∨ ¬ v 29 ∨ ¬ v 5 ∨ v 508 ∨ ¬ v 58 ∨ v 444 ∨ v 10 ∨ v 33 ∨ v 373 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : ¬ v 60 := fun z => rejected (Or.inl z)
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b2 : v 2 := u7x0 (d15182 v h) b508 (neg2 b379) b60 b10 b33 b373
  have b26 : v 26 := u8x0 (d14688 v h) b411 b27 b18 b476 b444 b475 b60
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b299 : ¬ v 299 := u15x0 (d15206 v h) b9 b27 (neg2 b5) (neg2 b2) b443 b475 b411 (neg2 b379) b60 b444 b10 b373 b18 b476
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b430 : ¬ v 430 := u2x0 h.g25.c2239 (neg2 b347)
  have b414 : ¬ v 414 := u3x0 h.g25.c2194 (neg2 b347) b10
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b429 : v 429 := u5x4 (d9912 v h) b60 (neg2 b379) b10 b430
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b281 : v 281 := u2x1 h.g25.c2235 (neg2 b429)
  have b3 : v 3 := u3x2 h.g24.c2183 (neg2 b413) (neg2 b275)
  have b445 : ¬ v 445 := u3x0 h.g26.c2310 (neg2 b281) b18
  have b8 : ¬ v 8 := u6x2 (d6855 v h) b10 b27 (neg2 b5) (neg2 b3) (neg2 b2)
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b293 : ¬ v 293 := u3x1 h.g24.c2185 (neg2 b413) b8
  have b477 : v 477 := u5x2 (d10366 v h) (neg2 b335) b27 b476 b475
  exact u2x2 h.g28.c2434 (neg2 b477) b293

theorem d15237 (v : Nat → Prop) (h : Inputs v) : ¬ v 509 ∨ v 208 ∨ v 414 ∨ ¬ v 85 ∨ v 207 ∨ v 544 ∨ v 27 ∨ v 206 ∨ v 543 ∨ ¬ v 376 ∨ v 475 ∨ v 411 ∨ v 6 ∨ v 10 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inl z))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b477 : v 477 := u7x0 (d10375 v h) b476 b475 (neg2 b509) b208 b207 b206
  have b413 : ¬ v 413 := u3x0 h.g24.c2186 (neg2 b299) b10
  have b546 : v 546 := u6x2 (d10139 v h) b10 (neg2 b299) b544 b543 (neg2 b85)
  have b287 : ¬ v 287 := u3x1 h.g28.c2437 (neg2 b477) b27
  have b61 : ¬ v 61 := u5x0 (d10427 v h) b6 b414 b413 b411
  have b335 : ¬ v 335 := u3x1 h.g31.c2738 (neg2 b546) b6
  have b453 : ¬ v 453 := u2x0 h.g26.c2339 b287
  have b454 : v 454 := u5x4 (d9928 v h) b61 (neg2 b376) b453 b18
  exact u2x2 h.g26.c2342 (neg2 b454) b335

theorem d15238 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ v 508 ∨ ¬ v 68 ∨ v 6 ∨ v 444 ∨ v 4 ∨ v 10 ∨ v 33 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b81 : ¬ v 81 := u3x1 h.g7.c619 (neg2 b68) b33
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b5 : v 5 := u12x0 (d15227 v h) b63 b508 (neg2 b68) b6 b444 b4 b10 b33 b59 b18 b476
  have b29 : v 29 := u13x0 (d15233 v h) (neg2 b5) b508 b206 b242 (neg2 b58) b6 b4 b10 b33 b373 b138 b476
  have b27 : ¬ v 27 := u14x0 (d15235 v h) (neg2 b29) (neg2 b5) b63 b508 (neg2 b58) b6 b444 b4 b10 b33 b59 b18 b476
  have b60 : v 60 := u12x0 (d15236 v h) b27 (neg2 b29) (neg2 b5) b508 (neg2 b58) b444 b10 b33 b373 b18 b476
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b207 : ¬ v 207 := u3x0 (d9049 v h) b27 (neg2 b74)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b329 : ¬ v 329 := u9x0 (d8351 v h) b544 b6 b444 b443 b4 b543 (neg2 b85) b18
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b509 : ¬ v 509 := u16x0 (d15237 v h) b208 b414 (neg2 b85) b207 b544 b27 b206 b543 (neg2 b376) b475 b411 b6 b10 b18 b476
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b546 : ¬ v 546 := u3x0 h.g31.c2740 (neg2 b347) b10
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b299 : ¬ v 299 := u6x1 (d10139 v h) b10 b546 b544 b543 (neg2 b85)
  have b287 : ¬ v 287 := u6x1 (d10141 v h) b6 b546 b544 b543 (neg2 b85)
  have b281 : ¬ v 281 := u6x0 (d10140 v h) b4 b546 b544 b543 (neg2 b85)
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b513 : ¬ v 513 := u2x0 h.g29.c2580 b299
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b453 : ¬ v 453 := u2x0 h.g26.c2339 b287
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b514 : v 514 := u4x2 (d9770 v h) b63 b513 b33
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b21 : v 21 := u5x0 (d10345 v h) (neg2 b347) b445 b443 b444
  have b454 : v 454 := u5x4 (d9929 v h) (neg2 b60) (neg2 b376) b453 b18
  have b78 : ¬ v 78 := u3x0 (d8262 v h) b414 b413
  have b49 : v 49 := u2x1 h.g29.c2585 (neg2 b514)
  have b477 : v 477 := u5x2 (d10366 v h) (neg2 b335) b27 b476 b475
  have b26 : v 26 := u10x3 (d13384 v h) b99 b78 b18 (neg2 b21) b148 (neg2 b29) b153 (neg2 b74) (neg2 b73)
  have b50 : v 50 := u2x1 h.g26.c2344 (neg2 b454)
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  exact u4x4 h.g5.c477 (neg2 b25) (neg2 b26) (neg2 b49) (neg2 b50)

theorem d15239 (v : Nat → Prop) (h : Inputs v) : ¬ v 509 ∨ ¬ v 26 ∨ v 60 ∨ ¬ v 27 ∨ v 5 ∨ ¬ v 63 ∨ v 508 ∨ v 242 ∨ v 241 ∨ ¬ v 58 ∨ v 6 ∨ v 444 ∨ v 10 ∨ v 33 ∨ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b583 : ¬ v 583 := u2x0 (d8439 v h) b33
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b429 : ¬ v 429 := u2x0 h.g25.c2236 (neg2 b299)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b430 : v 430 := u5x3 (d9912 v h) b60 (neg2 b379) b10 b429
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b390 : v 390 := u5x2 (d9716 v h) b59 (neg2 b377) b5 b389
  have b53 : v 53 := u2x1 h.g25.c2240 (neg2 b430)
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b35 : v 35 := u7x1 (d15166 v h) (neg2 b375) b5 b443 b508 b444 b33
  have b51 : v 51 := u2x1 h.g23.c2092 (neg2 b390)
  have b586 : ¬ v 586 := u3x0 h.g36.c3156 (neg2 b323) b33
  have b37 : ¬ v 37 := u4x1 h.g6.c547 (neg2 b35) (neg2 b51) (neg2 b53)
  have b584 : ¬ v 584 := u3x0 h.g36.c3144 (neg2 b63) b37
  have b612 : ¬ v 612 := u3x0 h.g39.c3441 (neg2 b63) b37
  have b95 : ¬ v 95 := u6x3 (d10219 v h) b37 (neg2 b299) b586 b584 b583
  have b102 : ¬ v 102 := u16x2 (d15184 v h) (neg2 b375) (neg2 b26) b5 (neg2 b27) b443 b411 b612 b508 (neg2 b379) (neg2 b377) b60 b6 b444 b10 b33
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  exact u4x4 (d10000 v h) b102 b243 b242 b241

theorem d15240 (v : Nat → Prop) (h : Inputs v) : v 60 ∨ ¬ v 27 ∨ v 29 ∨ v 5 ∨ ¬ v 63 ∨ v 508 ∨ v 206 ∨ v 242 ∨ v 241 ∨ ¬ v 58 ∨ v 6 ∨ v 444 ∨ v 10 ∨ v 33 ∨ v 59 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : ¬ v 60 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b608 : ¬ v 608 := u3x0 h.g38.c3400 (neg2 b63) b29
  have b552 : ¬ v 552 := u3x0 h.g32.c2806 (neg2 b63) b29
  have b580 : ¬ v 580 := u3x0 h.g35.c3103 (neg2 b63) b29
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b551 : ¬ v 551 := u2x0 h.g32.c2786 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b2 : v 2 := u7x0 (d15182 v h) b508 (neg2 b379) b60 b10 b33 b373
  have b26 : v 26 := u8x0 (d15212 v h) b29 b60 b508 (neg2 b58) b10 b507 b476
  have b509 : ¬ v 509 := u15x0 (d15239 v h) (neg2 b26) b60 (neg2 b27) b5 (neg2 b63) b508 b242 b241 (neg2 b58) b6 b444 b10 b33 b59
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b477 : v 477 := u5x2 (d10362 v h) (neg2 b347) b29 b476 b475
  have b582 : ¬ v 582 := u3x0 h.g35.c3119 (neg2 b347) b29
  have b554 : ¬ v 554 := u3x0 h.g32.c2822 (neg2 b347) b29
  have b610 : ¬ v 610 := u3x0 h.g38.c3416 (neg2 b347) b29
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b7 : v 7 := u3x2 h.g23.c2059 (neg2 b374) (neg2 b293)
  have b28 : ¬ v 28 := u4x3 h.g0.c65 (neg2 b2) (neg2 b7) (neg2 b26)
  have b101 : ¬ v 101 := u6x4 (d10264 v h) b28 (neg2 b293) b610 b608 b607
  have b94 : ¬ v 94 := u6x4 (d10208 v h) b28 (neg2 b293) b582 b579 b580
  have b87 : ¬ v 87 := u6x5 (d10152 v h) b28 (neg2 b293) b554 b552 b551
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b207 : ¬ v 207 := u2x0 h.g12.c1036 b87
  exact u4x4 (d10309 v h) b101 b208 b207 b206

theorem d15241 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ ¬ v 63 ∨ v 508 ∨ v 543 ∨ v 443 ∨ v 411 ∨ v 6 ∨ v 444 ∨ v 4 ∨ v 10 ∨ v 507 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b329 : ¬ v 329 := u9x0 (d8351 v h) b544 b6 b444 b443 b4 b543 (neg2 b85) b18
  have b299 : ¬ v 299 := u7x4 (d11698 v h) (neg2 b63) b543 b411 b10 b4 (neg2 b85)
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b413 : v 413 := u5x3 (d10426 v h) (neg2 b63) b10 b414 b411
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b546 : ¬ v 546 := u3x0 h.g31.c2740 (neg2 b347) b10
  exact u6x6 (d10140 v h) (neg2 b281) b4 b546 b544 b543 (neg2 b85)

theorem d15242 (v : Nat → Prop) (h : Inputs v) : ¬ v 509 ∨ v 207 ∨ ¬ v 26 ∨ v 580 ∨ v 29 ∨ ¬ v 2 ∨ ¬ v 68 ∨ v 33 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b81 : ¬ v 81 := u3x1 h.g7.c619 (neg2 b68) b33
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b477 : ¬ v 477 := u3x0 h.g28.c2438 (neg2 b299) b29
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b208 : v 208 := u7x4 (d10375 v h) b477 b476 b475 (neg2 b509) b207 b206
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b7 : v 7 := u3x2 h.g23.c2067 (neg2 b375) (neg2 b341)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b28 : ¬ v 28 := u4x3 h.g0.c65 (neg2 b2) (neg2 b7) (neg2 b26)
  have b582 : v 582 := u6x2 (d10214 v h) (neg2 b299) b29 b579 (neg2 b94) b580
  exact u3x3 h.g35.c3118 (neg2 b582) (neg2 b341) b28

theorem d15243 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 5 ∨ v 60 ∨ ¬ v 63 ∨ v 508 ∨ ¬ v 68 ∨ v 6 ∨ v 444 ∨ v 10 ∨ v 33 ∨ v 59 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b2 : v 2 := u7x0 (d15182 v h) b508 (neg2 b379) b60 b10 b33 b373
  have b74 : v 74 := u2x0 h.g11.c1008 (neg2 b63)
  have b81 : ¬ v 81 := u3x1 h.g7.c619 (neg2 b68) b33
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b580 : ¬ v 580 := u3x0 h.g35.c3103 (neg2 b63) b29
  have b608 : ¬ v 608 := u3x0 h.g38.c3400 (neg2 b63) b29
  have b26 : v 26 := u8x0 (d15212 v h) b29 b60 b508 (neg2 b58) b10 b507 b476
  have b27 : ¬ v 27 := u16x1 (d15240 v h) b60 b29 b5 (neg2 b63) b508 b206 b242 b241 (neg2 b58) b6 b444 b10 b33 b59 b476
  have b207 : ¬ v 207 := u3x0 (d9049 v h) b27 (neg2 b74)
  have b509 : ¬ v 509 := u9x0 (d15242 v h) b207 (neg2 b26) b580 b29 (neg2 b2) (neg2 b68) b33 b476
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b477 : v 477 := u5x2 (d10362 v h) (neg2 b347) b29 b476 b475
  have b582 : ¬ v 582 := u3x0 h.g35.c3119 (neg2 b347) b29
  have b610 : ¬ v 610 := u3x0 h.g38.c3416 (neg2 b347) b29
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b7 : v 7 := u3x2 h.g23.c2059 (neg2 b374) (neg2 b293)
  have b28 : ¬ v 28 := u4x3 h.g0.c65 (neg2 b2) (neg2 b7) (neg2 b26)
  have b101 : ¬ v 101 := u6x4 (d10264 v h) b28 (neg2 b293) b610 b608 b607
  have b94 : ¬ v 94 := u6x4 (d10208 v h) b28 (neg2 b293) b582 b579 b580
  have b208 : v 208 := u4x1 (d10309 v h) b101 b207 b206
  exact u2x2 h.g12.c1043 (neg2 b208) b94

theorem d15244 (v : Nat → Prop) (h : Inputs v) : ¬ v 509 ∨ v 9 ∨ v 27 ∨ v 5 ∨ ¬ v 63 ∨ v 508 ∨ ¬ v 68 ∨ v 444 ∨ v 33 ∨ v 59 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b74 : v 74 := u2x0 h.g11.c1008 (neg2 b63)
  have b207 : ¬ v 207 := u3x0 (d9049 v h) b27 (neg2 b74)
  have b81 : ¬ v 81 := u3x1 h.g7.c619 (neg2 b68) b33
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b397 : ¬ v 397 := u2x0 h.g23.c2110 (neg2 b299)
  have b375 : v 375 := u5x1 (d10590 v h) b9 b373 (neg2 b299) (neg2 b379)
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b398 : v 398 := u5x4 (d9721 v h) (neg2 b63) (neg2 b379) b9 b397
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b335 : ¬ v 335 := u3x1 h.g23.c2066 (neg2 b375) b5
  have b35 : v 35 := u7x1 (d15166 v h) (neg2 b375) b5 b443 b508 b444 b33
  have b390 : v 390 := u5x2 (d9716 v h) b59 (neg2 b377) b5 b389
  have b53 : v 53 := u2x1 h.g24.c2114 (neg2 b398)
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  have b445 : v 445 := u4x1 (d10342 v h) b335 b443 b444
  have b51 : v 51 := u2x1 h.g23.c2092 (neg2 b390)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b37 : ¬ v 37 := u4x1 h.g6.c547 (neg2 b35) (neg2 b51) (neg2 b53)
  have b477 : ¬ v 477 := u3x0 h.g28.c2437 (neg2 b287) b27
  have b612 : ¬ v 612 := u3x0 h.g39.c3441 (neg2 b63) b37
  have b208 : v 208 := u7x4 (d10375 v h) b477 b476 b475 (neg2 b509) b207 b206
  have b102 : ¬ v 102 := u5x4 (d10275 v h) b37 (neg2 b299) b614 b612
  have b243 : ¬ v 243 := u6x3 (d10368 v h) b477 b476 b475 (neg2 b509) (neg2 b208)
  exact u4x4 (d10000 v h) b102 b243 b242 b241

theorem d15245 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 60 ∨ ¬ v 63 ∨ v 508 ∨ ¬ v 68 ∨ v 6 ∨ v 444 ∨ v 10 ∨ v 33 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b2 : v 2 := u7x0 (d15182 v h) b508 (neg2 b379) b60 b10 b33 b373
  have b81 : ¬ v 81 := u3x1 h.g7.c619 (neg2 b68) b33
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b29 : v 29 := u12x0 (d15243 v h) b5 b60 (neg2 b63) b508 (neg2 b68) b6 b444 b10 b33 b59 b476
  have b27 : ¬ v 27 := u8x0 (d15215 v h) (neg2 b29) b60 (neg2 b58) b6 b444 b10 b18
  have b26 : v 26 := u8x0 (d14688 v h) b411 b27 b18 b476 b444 b475 b60
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b509 : ¬ v 509 := u11x0 (d15244 v h) b9 b27 b5 (neg2 b63) b508 (neg2 b68) b444 b33 b59 b476
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b389 : v 389 := u5x4 (d9716 v h) b59 (neg2 b377) b390 b5
  have b397 : v 397 := u5x3 (d9720 v h) b59 (neg2 b379) b9 b398
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b287 : ¬ v 287 := u3x1 h.g23.c2058 (neg2 b374) b5
  have b43 : v 43 := u2x1 h.g23.c2089 (neg2 b389)
  have b45 : v 45 := u2x1 h.g24.c2111 (neg2 b397)
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b35 : v 35 := u5x0 (d10121 v h) (neg2 b335) b509 b508 b507
  have b37 : ¬ v 37 := u4x1 h.g6.c519 (neg2 b35) (neg2 b43) (neg2 b45)
  have b584 : ¬ v 584 := u3x0 h.g36.c3144 (neg2 b63) b37
  have b614 : ¬ v 614 := u3x0 h.g39.c3457 (neg2 b347) b37
  have b586 : ¬ v 586 := u3x0 h.g36.c3160 (neg2 b347) b37
  have b612 : ¬ v 612 := u3x0 h.g39.c3441 (neg2 b63) b37
  have b95 : ¬ v 95 := u5x3 (d10484 v h) (neg2 b275) b33 b586 b584
  have b102 : ¬ v 102 := u5x4 (d10274 v h) (neg2 b275) b33 b614 b612
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  exact u4x4 (d10000 v h) b102 b243 b242 b241

theorem d15246 (v : Nat → Prop) (h : Inputs v) : v 508 ∨ ¬ v 68 ∨ v 6 ∨ v 444 ∨ v 4 ∨ v 10 ∨ v 33 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : ¬ v 508 := fun z => rejected (Or.inl z)
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b81 : ¬ v 81 := u3x1 h.g7.c619 (neg2 b68) b33
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b63 : v 63 := u11x0 (d15238 v h) b508 (neg2 b68) b6 b444 b4 b10 b33 b59 b18 b476
  have b85 : ¬ v 85 := u12x0 (d15241 v h) (neg2 b63) b508 b543 b443 b411 b6 b444 b4 b10 b507 b18
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b60 : ¬ v 60 := u3x0 (d10456 v h) b137 b138
  have b5 : v 5 := u12x0 (d15245 v h) b60 (neg2 b63) b508 (neg2 b68) b6 b444 b10 b33 b59 b18 b476
  have b29 : v 29 := u13x0 (d15233 v h) (neg2 b5) b508 b206 b242 (neg2 b58) b6 b4 b10 b33 b373 b138 b476
  have b27 : ¬ v 27 := u8x0 (d15215 v h) (neg2 b29) b60 (neg2 b58) b6 b444 b10 b18
  exact u12x12 (d15236 v h) b60 b27 (neg2 b29) (neg2 b5) b508 (neg2 b58) b444 b10 b33 b373 b18 b476

theorem d15249 (v : Nat → Prop) (h : Inputs v) : ¬ v 207 ∨ v 401 ∨ v 554 ∨ ¬ v 8 ∨ ¬ v 7 ∨ ¬ v 53 ∨ ¬ v 51 ∨ v 606 ∨ ¬ v 445 ∨ v 552 ∨ v 5 ∨ v 79 ∨ ¬ v 63 ∨ ¬ v 75 ∨ v 603 ∨ v 551 ∨ ¬ v 380 ∨ v 6 ∨ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b207 : v 207 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b401 : ¬ v 401 := fun z => rejected (Or.inr (Or.inl z))
  have b554 : ¬ v 554 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b606 : ¬ v 606 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b552 : ¬ v 552 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b603 : ¬ v 603 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b551 : ¬ v 551 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b380 : v 380 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b72 : v 72 := u2x0 h.g8.c732 (neg2 b63)
  have b57 : v 57 := u2x0 h.g7.c594 (neg2 b63)
  have b87 : v 87 := u2x1 h.g12.c1036 (neg2 b207)
  have b20 : v 20 := u3x1 (d12793 v h) (neg2 b207) (neg2 b75)
  have b305 : v 305 := u5x0 (d10151 v h) b554 b552 b551 (neg2 b87)
  have b22 : v 22 := u3x2 h.g26.c2313 (neg2 b445) (neg2 b305)
  have b11 : ¬ v 11 := u4x1 h.g0.c48 (neg2 b7) (neg2 b20) (neg2 b22)
  have b12 : ¬ v 12 := u4x1 h.g2.c188 (neg2 b8) (neg2 b20) (neg2 b22)
  have b177 : ¬ v 177 := u2x0 h.g10.c925 b11
  have b402 : v 402 := u5x4 (d9722 v h) b59 (neg2 b380) b11 b401
  have b182 : ¬ v 182 := u2x0 h.g10.c939 b12
  have b54 : v 54 := u2x1 h.g24.c2125 (neg2 b402)
  have b100 : v 100 := u10x6 (d14777 v h) b79 (neg2 b57) (neg2 b72) b5 (neg2 b7) (neg2 b8) b182 b6 b177
  have b19 : ¬ v 19 := u4x0 h.g4.c408 (neg2 b22) (neg2 b51) (neg2 b54)
  have b21 : ¬ v 21 := u4x0 h.g5.c415 (neg2 b22) (neg2 b53) (neg2 b54)
  have b604 : v 604 := u6x3 (d10261 v h) b19 (neg2 b287) (neg2 b100) b603 b606
  exact u3x3 h.g38.c3359 (neg2 b604) (neg2 b63) b21

theorem d15250 (v : Nat → Prop) (h : Inputs v) : v 55 ∨ v 405 ∨ ¬ v 8 ∨ ¬ v 7 ∨ v 437 ∨ v 60 ∨ ¬ v 381 ∨ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : ¬ v 55 := fun z => rejected (Or.inl z)
  have b405 : ¬ v 405 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b437 : ¬ v 437 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b381 : v 381 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b406 : ¬ v 406 := u2x0 h.g24.c2136 b55
  have b438 : ¬ v 438 := u2x0 h.g25.c2262 b55
  have b13 : v 13 := u5x4 (d9724 v h) b59 (neg2 b381) b406 b405
  have b14 : v 14 := u5x3 (d9920 v h) b60 (neg2 b381) b438 b437
  exact u4x4 h.g0.c21 (neg2 b7) (neg2 b13) (neg2 b8) (neg2 b14)

theorem d15251 (v : Nat → Prop) (h : Inputs v) : v 275 ∨ v 554 ∨ v 582 ∨ ¬ v 8 ∨ ¬ v 7 ∨ ¬ v 53 ∨ ¬ v 51 ∨ v 437 ∨ v 550 ∨ v 578 ∨ v 606 ∨ ¬ v 445 ∨ v 29 ∨ v 5 ∨ v 79 ∨ v 60 ∨ ¬ v 508 ∨ ¬ v 75 ∨ v 603 ∨ v 579 ∨ v 551 ∨ v 547 ∨ v 475 ∨ v 575 ∨ ¬ v 380 ∨ ¬ v 381 ∨ v 6 ∨ v 59 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : ¬ v 275 := fun z => rejected (Or.inl z)
  have b554 : ¬ v 554 := fun z => rejected (Or.inr (Or.inl z))
  have b582 : ¬ v 582 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b437 : ¬ v 437 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b606 : ¬ v 606 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b603 : ¬ v 603 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b551 : ¬ v 551 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b380 : v 380 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))
  have b381 : v 381 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))))))
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b552 : ¬ v 552 := u3x0 h.g32.c2806 (neg2 b63) b29
  have b580 : ¬ v 580 := u3x0 h.g35.c3103 (neg2 b63) b29
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b401 : ¬ v 401 := u2x0 h.g24.c2120 b275
  have b405 : ¬ v 405 := u2x0 h.g24.c2131 b275
  have b207 : ¬ v 207 := u19x0 (d15249 v h) b401 b554 (neg2 b8) (neg2 b7) (neg2 b53) (neg2 b51) b606 (neg2 b445) b552 b5 b79 (neg2 b63) (neg2 b75) b603 b551 (neg2 b380) b6 b59
  have b208 : v 208 := u6x3 (d10511 v h) b476 b475 (neg2 b508) b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b311 : v 311 := u5x0 (d10207 v h) b582 b579 (neg2 b94) b580
  have b23 : v 23 := u3x2 h.g26.c2314 (neg2 b445) (neg2 b311)
  have b55 : v 55 := u8x0 (d15250 v h) b405 (neg2 b8) (neg2 b7) b437 b60 (neg2 b381) b59
  have b19 : ¬ v 19 := u4x0 h.g4.c409 (neg2 b23) (neg2 b51) (neg2 b55)
  have b21 : ¬ v 21 := u4x0 h.g5.c416 (neg2 b23) (neg2 b53) (neg2 b55)
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  exact u9x9 (d10629 v h) (neg2 b287) b576 b575 b550 b578 b19 (neg2 b75) b548 b547

theorem d15252 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ ¬ v 53 ∨ ¬ v 51 ∨ v 437 ∨ v 550 ∨ v 578 ∨ v 606 ∨ ¬ v 414 ∨ ¬ v 375 ∨ ¬ v 27 ∨ v 29 ∨ v 5 ∨ ¬ v 3 ∨ v 79 ∨ ¬ v 136 ∨ v 60 ∨ ¬ v 508 ∨ ¬ v 75 ∨ v 603 ∨ v 579 ∨ v 551 ∨ v 547 ∨ v 443 ∨ v 475 ∨ v 575 ∨ ¬ v 380 ∨ ¬ v 381 ∨ v 6 ∨ v 444 ∨ v 59 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b437 : ¬ v 437 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b606 : ¬ v 606 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b603 : ¬ v 603 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b551 : ¬ v 551 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
  have b380 : v 380 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))
  have b381 : v 381 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))))))))
  have b335 : ¬ v 335 := u3x1 h.g23.c2066 (neg2 b375) b5
  have b445 : v 445 := u4x1 (d10342 v h) b335 b443 b444
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b580 : ¬ v 580 := u3x0 h.g35.c3103 (neg2 b63) b29
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b7 : v 7 := u3x2 h.g23.c2067 (neg2 b375) (neg2 b341)
  have b8 : v 8 := u3x2 h.g25.c2193 (neg2 b414) (neg2 b341)
  have b28 : ¬ v 28 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b25)
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  have b554 : ¬ v 554 := u3x0 h.g32.c2821 (neg2 b341) b28
  have b275 : v 275 := u29x0 (d15251 v h) b554 b582 (neg2 b8) (neg2 b7) (neg2 b53) (neg2 b51) b437 b550 b578 b606 (neg2 b445) b29 b5 b79 b60 (neg2 b508) (neg2 b75) b603 b579 b551 b547 b475 b575 (neg2 b380) (neg2 b381) b6 b59 b476
  have b17 : v 17 := u3x2 h.g26.c2309 (neg2 b445) (neg2 b275)
  have b20 : ¬ v 20 := u4x3 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b17)
  have b19 : ¬ v 19 := u4x1 h.g3.c310 (neg2 b17) (neg2 b25) (neg2 b27)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b208 : v 208 := u6x3 (d10511 v h) b476 b475 (neg2 b508) b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b311 : v 311 := u5x0 (d10207 v h) b582 b579 (neg2 b94) b580
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b405 : ¬ v 405 := u2x0 h.g24.c2132 (neg2 b311)
  have b23 : v 23 := u3x2 h.g26.c2314 (neg2 b445) (neg2 b311)
  have b172 : v 172 := u3x1 (d10330 v h) (neg2 b136) b173
  have b55 : v 55 := u8x0 (d15250 v h) b405 (neg2 b8) (neg2 b7) b437 b60 (neg2 b381) b59
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b21 : ¬ v 21 := u4x0 h.g5.c416 (neg2 b23) (neg2 b53) (neg2 b55)
  have b548 : v 548 := u9x0 (d6282 v h) b444 b475 (neg2 b86) b547 b443 b20 b476 b19
  exact u3x3 h.g32.c2765 (neg2 b548) (neg2 b63) b21

theorem d15253 (v : Nat → Prop) (h : Inputs v) : ¬ v 52 ∨ ¬ v 20 ∨ ¬ v 53 ∨ ¬ v 51 ∨ ¬ v 287 ∨ v 550 ∨ v 578 ∨ ¬ v 63 ∨ ¬ v 75 ∨ v 547 ∨ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b21 : ¬ v 21 := u4x1 h.g4.c411 (neg2 b20) (neg2 b52) (neg2 b53)
  have b19 : ¬ v 19 := u4x0 h.g4.c406 (neg2 b20) (neg2 b51) (neg2 b52)
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  exact u9x9 (d10629 v h) (neg2 b287) b576 b575 b550 b578 b19 (neg2 b75) b548 b547

theorem d15254 (v : Nat → Prop) (h : Inputs v) : ¬ v 359 ∨ ¬ v 8 ∨ ¬ v 7 ∨ ¬ v 414 ∨ ¬ v 375 := by
  apply Classical.byContradiction
  intro rejected
  have b359 : v 359 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b13 : v 13 := u3x2 h.g23.c2070 (neg2 b375) (neg2 b359)
  have b14 : v 14 := u3x2 h.g25.c2196 (neg2 b414) (neg2 b359)
  exact u4x4 h.g0.c21 (neg2 b7) (neg2 b13) (neg2 b8) (neg2 b14)

theorem d15255 (v : Nat → Prop) (h : Inputs v) : ¬ v 375 ∨ ¬ v 27 ∨ v 29 ∨ v 5 ∨ ¬ v 136 ∨ v 60 ∨ ¬ v 508 ∨ ¬ v 75 ∨ ¬ v 68 ∨ v 6 ∨ v 444 ∨ v 10 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b79 : ¬ v 79 := u3x1 h.g8.c755 (neg2 b136) b18
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b603 : ¬ v 603 := u2x0 h.g37.c3339 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b551 : ¬ v 551 := u2x0 h.g32.c2786 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b414 : v 414 := u5x0 (d10499 v h) b411 (neg2 b68) (neg2 b136) (neg2 b375)
  have b335 : ¬ v 335 := u3x1 h.g23.c2066 (neg2 b375) b5
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b445 : v 445 := u4x1 (d10342 v h) b335 b443 b444
  have b606 : ¬ v 606 := u3x0 h.g38.c3372 (neg2 b329) b18
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b550 : ¬ v 550 := u3x0 h.g32.c2778 (neg2 b329) b18
  have b281 : ¬ v 281 := u5x4 (d5657 v h) b18 b444 b443 (neg2 b329)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b421 : ¬ v 421 := u2x0 h.g25.c2213 b281
  have b425 : ¬ v 425 := u2x0 h.g25.c2224 b281
  have b429 : ¬ v 429 := u2x0 h.g25.c2235 b281
  have b437 : ¬ v 437 := u2x0 h.g25.c2257 b281
  have b422 : v 422 := u5x3 (d9904 v h) b60 (neg2 b377) b6 b421
  have b430 : v 430 := u5x3 (d9912 v h) b60 (neg2 b379) b10 b429
  have b51 : v 51 := u2x1 h.g25.c2218 (neg2 b422)
  have b53 : v 53 := u2x1 h.g25.c2240 (neg2 b430)
  have b477 : v 477 := u31x0 (d15252 v h) (neg2 b53) (neg2 b51) b437 b550 b578 b606 (neg2 b414) (neg2 b375) (neg2 b27) b29 b5 (neg2 b3) b79 (neg2 b136) b60 (neg2 b508) (neg2 b75) b603 b579 b551 b547 b443 b475 b575 (neg2 b380) (neg2 b381) b6 b444 b59 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b20 : v 20 := u3x2 h.g26.c2311 (neg2 b445) (neg2 b293)
  have b52 : ¬ v 52 := u11x0 (d15253 v h) (neg2 b20) (neg2 b53) (neg2 b51) (neg2 b287) b550 b578 (neg2 b63) (neg2 b75) b547 b575
  have b394 : ¬ v 394 := u2x0 h.g23.c2103 b52
  have b426 : ¬ v 426 := u2x0 h.g25.c2229 b52
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b8 : v 8 := u5x2 (d9908 v h) b60 (neg2 b378) b426 b425
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b275 : ¬ v 275 := u3x1 h.g26.c2309 (neg2 b445) b17
  have b359 : ¬ v 359 := u5x0 (d15254 v h) (neg2 b8) (neg2 b7) (neg2 b414) (neg2 b375)
  have b582 : ¬ v 582 := u2x0 h.g35.c3114 b359
  have b554 : v 554 := u29x1 (d15251 v h) b275 b582 (neg2 b8) (neg2 b7) (neg2 b53) (neg2 b51) b437 b550 b578 b606 (neg2 b445) b29 b5 b79 b60 (neg2 b508) (neg2 b75) b603 b579 b551 b547 b475 b575 (neg2 b380) (neg2 b381) b6 b59 b476
  have b353 : v 353 := u2x1 h.g32.c2817 (neg2 b554)
  have b12 : v 12 := u3x2 h.g25.c2195 (neg2 b414) (neg2 b353)
  have b11 : v 11 := u3x2 h.g23.c2069 (neg2 b375) (neg2 b353)
  exact u4x4 h.g0.c20 (neg2 b7) (neg2 b11) (neg2 b8) (neg2 b12)

theorem d15257 (v : Nat → Prop) (h : Inputs v) : ¬ v 311 ∨ ¬ v 7 ∨ ¬ v 8 ∨ ¬ v 413 ∨ ¬ v 374 := by
  apply Classical.byContradiction
  intro rejected
  have b311 : v 311 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b413 : v 413 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b14 : v 14 := u3x2 h.g24.c2188 (neg2 b413) (neg2 b311)
  have b13 : v 13 := u3x2 h.g23.c2062 (neg2 b374) (neg2 b311)
  exact u4x4 h.g0.c21 (neg2 b7) (neg2 b13) (neg2 b8) (neg2 b14)

theorem d15258 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 26 ∨ ¬ v 8 ∨ ¬ v 341 ∨ ¬ v 413 ∨ ¬ v 374 ∨ v 29 ∨ ¬ v 2 ∨ ¬ v 508 ∨ v 206 ∨ v 579 ∨ v 551 ∨ v 475 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b413 : v 413 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b551 : ¬ v 551 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b552 : ¬ v 552 := u3x0 h.g32.c2806 (neg2 b63) b29
  have b580 : ¬ v 580 := u3x0 h.g35.c3103 (neg2 b63) b29
  have b28 : ¬ v 28 := u4x3 h.g0.c65 (neg2 b2) (neg2 b7) (neg2 b26)
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  have b554 : ¬ v 554 := u3x0 h.g32.c2821 (neg2 b341) b28
  have b311 : ¬ v 311 := u5x0 (d15257 v h) (neg2 b7) (neg2 b8) (neg2 b413) (neg2 b374)
  have b94 : ¬ v 94 := u5x3 (d10207 v h) b311 b582 b579 b580
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b207 : v 207 := u6x4 (d10511 v h) b476 b475 (neg2 b508) b208 b206
  have b87 : v 87 := u2x1 h.g12.c1036 (neg2 b207)
  have b305 : v 305 := u5x0 (d10151 v h) b554 b552 b551 (neg2 b87)
  have b12 : v 12 := u3x2 h.g24.c2187 (neg2 b413) (neg2 b305)
  have b11 : v 11 := u3x2 h.g23.c2061 (neg2 b374) (neg2 b305)
  exact u4x4 h.g0.c20 (neg2 b7) (neg2 b11) (neg2 b8) (neg2 b12)

theorem d15259 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 20 ∨ v 394 ∨ ¬ v 45 ∨ ¬ v 43 ∨ ¬ v 281 ∨ ¬ v 335 ∨ ¬ v 374 ∨ v 29 ∨ v 79 ∨ ¬ v 63 ∨ v 603 ∨ v 547 ∨ ¬ v 379 ∨ ¬ v 378 ∨ v 575 ∨ v 59 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b394 : ¬ v 394 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b335 : v 335 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b603 : ¬ v 603 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b77 : v 77 := u2x0 h.g18.c1656 (neg2 b63)
  have b293 : ¬ v 293 := u3x1 h.g23.c2059 (neg2 b374) b7
  have b393 : v 393 := u5x2 (d9718 v h) b59 (neg2 b378) b394 b7
  have b493 : ¬ v 493 := u2x0 h.g28.c2487 b293
  have b44 : v 44 := u2x1 h.g23.c2100 (neg2 b393)
  have b494 : v 494 := u5x3 (d9961 v h) (neg2 b63) (neg2 b379) b493 b29
  have b19 : ¬ v 19 := u4x0 h.g4.c378 (neg2 b20) (neg2 b43) (neg2 b44)
  have b21 : ¬ v 21 := u4x1 h.g4.c383 (neg2 b20) (neg2 b44) (neg2 b45)
  have b53 : v 53 := u2x1 h.g28.c2492 (neg2 b494)
  have b578 : ¬ v 578 := u3x0 h.g35.c3076 (neg2 b335) b19
  have b606 : ¬ v 606 := u3x0 h.g38.c3373 (neg2 b335) b19
  have b550 : ¬ v 550 := u3x0 h.g32.c2779 (neg2 b335) b19
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b604 : ¬ v 604 := u3x0 h.g38.c3359 (neg2 b63) b21
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  have b51 : ¬ v 51 := u4x2 h.g6.c575 (neg2 b43) (neg2 b45) (neg2 b53)
  have b93 : ¬ v 93 := u6x5 (d10200 v h) (neg2 b281) b18 b576 b578 b575
  have b100 : ¬ v 100 := u6x2 (d10260 v h) (neg2 b281) b18 b604 b603 b606
  have b86 : ¬ v 86 := u6x2 (d10147 v h) (neg2 b281) b18 b548 b547 b550
  have b203 : ¬ v 203 := u2x0 h.g11.c996 b93
  have b204 : ¬ v 204 := u2x0 h.g11.c999 b100
  have b202 : ¬ v 202 := u2x0 h.g11.c993 b86
  exact u6x6 (d9852 v h) b79 (neg2 b77) b203 b204 b202 b51

theorem d15260 (v : Nat → Prop) (h : Inputs v) : ¬ v 582 ∨ v 477 ∨ v 445 ∨ ¬ v 58 ∨ v 444 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b582 : v 582 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inl z))
  have b445 : ¬ v 445 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b20 : v 20 := u5x1 (d10346 v h) (neg2 b341) b445 b443 b444
  have b359 : v 359 := u2x1 h.g35.c3114 (neg2 b582)
  have b28 : v 28 := u3x2 h.g35.c3118 (neg2 b582) (neg2 b341)
  have b31 : v 31 := u5x1 (d10364 v h) (neg2 b359) b477 b476 b475
  have b23 : v 23 := u5x0 (d10348 v h) (neg2 b359) b445 b443 b444
  exact u4x4 h.g3.c329 (neg2 b20) (neg2 b23) (neg2 b28) (neg2 b31)

theorem d15261 (v : Nat → Prop) (h : Inputs v) : ¬ v 554 ∨ v 477 ∨ v 445 ∨ ¬ v 58 ∨ v 444 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b554 : v 554 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inl z))
  have b445 : ¬ v 445 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b20 : v 20 := u5x1 (d10346 v h) (neg2 b341) b445 b443 b444
  have b353 : v 353 := u2x1 h.g32.c2817 (neg2 b554)
  have b28 : v 28 := u3x2 h.g32.c2821 (neg2 b554) (neg2 b341)
  have b22 : v 22 := u5x0 (d10347 v h) (neg2 b353) b445 b443 b444
  have b30 : v 30 := u5x0 (d10365 v h) (neg2 b353) b477 b476 b475
  exact u4x4 h.g3.c328 (neg2 b20) (neg2 b22) (neg2 b28) (neg2 b30)

theorem d15262 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ v 554 ∨ v 582 ∨ ¬ v 7 ∨ ¬ v 341 ∨ ¬ v 413 ∨ ¬ v 374 ∨ v 29 ∨ ¬ v 2 ∨ ¬ v 508 ∨ v 206 ∨ v 579 ∨ v 551 ∨ v 475 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b554 : ¬ v 554 := fun z => rejected (Or.inr (Or.inl z))
  have b582 : ¬ v 582 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b413 : v 413 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b551 : ¬ v 551 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b552 : ¬ v 552 := u3x0 h.g32.c2806 (neg2 b63) b29
  have b580 : ¬ v 580 := u3x0 h.g35.c3103 (neg2 b63) b29
  have b311 : ¬ v 311 := u5x0 (d15257 v h) (neg2 b7) (neg2 b8) (neg2 b413) (neg2 b374)
  have b26 : ¬ v 26 := u14x1 (d15258 v h) (neg2 b7) (neg2 b8) (neg2 b341) (neg2 b413) (neg2 b374) b29 (neg2 b2) (neg2 b508) b206 b579 b551 b475 b476
  have b94 : ¬ v 94 := u5x3 (d10207 v h) b311 b582 b579 b580
  have b87 : ¬ v 87 := u6x5 (d10157 v h) (neg2 b281) b26 b554 b552 b551
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b207 : ¬ v 207 := u2x0 h.g12.c1036 b87
  exact u6x6 (d10511 v h) b476 b475 (neg2 b508) b208 b207 b206

theorem d15263 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ ¬ v 45 ∨ ¬ v 43 ∨ v 445 ∨ ¬ v 374 ∨ v 29 ∨ ¬ v 2 ∨ v 79 ∨ v 60 ∨ ¬ v 508 ∨ v 206 ∨ ¬ v 58 ∨ v 444 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b445 : ¬ v 445 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b329 : ¬ v 329 := u5x0 (d10344 v h) b18 b445 b443 b444
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b426 : ¬ v 426 := u2x0 h.g25.c2227 b329
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b77 : v 77 := u2x0 h.g18.c1656 (neg2 b63)
  have b603 : ¬ v 603 := u2x0 h.g37.c3339 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b551 : ¬ v 551 := u2x0 h.g32.c2786 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b20 : v 20 := u5x1 (d10346 v h) (neg2 b341) b445 b443 b444
  have b7 : v 7 := u18x0 (d15259 v h) (neg2 b20) b394 (neg2 b45) (neg2 b43) (neg2 b281) (neg2 b335) (neg2 b374) b29 b79 (neg2 b63) b603 b547 (neg2 b379) (neg2 b378) b575 b59 b18
  have b582 : ¬ v 582 := u6x0 (d15260 v h) b477 b445 (neg2 b58) b444 b476
  have b554 : ¬ v 554 := u6x0 (d15261 v h) b477 b445 (neg2 b58) b444 b476
  have b8 : ¬ v 8 := u15x0 (d15262 v h) b554 b582 (neg2 b7) (neg2 b341) (neg2 b413) (neg2 b374) b29 (neg2 b2) (neg2 b508) b206 b579 b551 b475 b476
  have b293 : ¬ v 293 := u3x1 h.g24.c2185 (neg2 b413) b8
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b493 : ¬ v 493 := u2x0 h.g28.c2487 b293
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b494 : v 494 := u5x3 (d9961 v h) (neg2 b63) (neg2 b379) b493 b29
  have b19 : ¬ v 19 := u4x0 h.g4.c378 (neg2 b20) (neg2 b43) (neg2 b44)
  have b21 : ¬ v 21 := u4x1 h.g4.c383 (neg2 b20) (neg2 b44) (neg2 b45)
  have b53 : v 53 := u2x1 h.g28.c2492 (neg2 b494)
  have b578 : ¬ v 578 := u3x0 h.g35.c3076 (neg2 b335) b19
  have b606 : ¬ v 606 := u3x0 h.g38.c3373 (neg2 b335) b19
  have b550 : ¬ v 550 := u3x0 h.g32.c2779 (neg2 b335) b19
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b604 : ¬ v 604 := u3x0 h.g38.c3359 (neg2 b63) b21
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  have b51 : ¬ v 51 := u4x2 h.g6.c575 (neg2 b43) (neg2 b45) (neg2 b53)
  have b93 : ¬ v 93 := u6x5 (d10200 v h) (neg2 b281) b18 b576 b578 b575
  have b100 : ¬ v 100 := u6x2 (d10260 v h) (neg2 b281) b18 b604 b603 b606
  have b86 : ¬ v 86 := u6x2 (d10147 v h) (neg2 b281) b18 b548 b547 b550
  have b203 : ¬ v 203 := u2x0 h.g11.c996 b93
  have b204 : ¬ v 204 := u2x0 h.g11.c999 b100
  have b202 : ¬ v 202 := u2x0 h.g11.c993 b86
  exact u6x6 (d9852 v h) b79 (neg2 b77) b203 b204 b202 b51

theorem d15264 (v : Nat → Prop) (h : Inputs v) : ¬ v 207 ∨ ¬ v 477 ∨ v 445 ∨ ¬ v 136 ∨ v 443 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b207 : v 207 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b445 : ¬ v 445 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b173 : ¬ v 173 := u2x0 h.g41.c3847 (neg2 b207)
  have b172 : ¬ v 172 := u6x5 (d10352 v h) b445 b443 b444 (neg2 b207) (neg2 b477)
  exact u3x3 (d10330 v h) (neg2 b136) b172 b173

theorem d15265 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 23 ∨ ¬ v 86 ∨ v 280 ∨ ¬ v 208 ∨ v 277 ∨ ¬ v 8 ∨ v 438 ∨ ¬ v 275 ∨ ¬ v 3 ∨ v 60 ∨ v 276 ∨ ¬ v 381 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b277 : ¬ v 277 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b438 : ¬ v 438 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b276 : ¬ v 276 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b381 : v 381 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b14 : ¬ v 14 := u4x1 h.g2.c189 (neg2 b8) (neg2 b20) (neg2 b23)
  have b279 : v 279 := u7x5 (d10009 v h) b17 (neg2 b86) b280 b277 b276 (neg2 b275)
  have b437 : v 437 := u5x4 (d9920 v h) b60 (neg2 b381) b438 b14
  have b96 : v 96 := u2x1 h.g15.c1319 (neg2 b279)
  have b47 : v 47 := u2x1 h.g25.c2259 (neg2 b437)
  have b44 : v 44 := u3x2 h.g12.c1048 (neg2 b208) (neg2 b96)
  exact u4x4 h.g4.c385 (neg2 b20) (neg2 b23) (neg2 b44) (neg2 b47)

theorem d15266 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ v 29 ∨ v 5 ∨ ¬ v 136 ∨ v 60 ∨ ¬ v 508 ∨ ¬ v 68 ∨ v 6 ∨ v 444 ∨ v 10 ∨ v 33 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b580 : ¬ v 580 := u3x0 h.g35.c3103 (neg2 b63) b29
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b79 : ¬ v 79 := u3x1 h.g8.c755 (neg2 b136) b18
  have b294 : ¬ v 294 := u2x0 h.g16.c1429 (neg2 b63)
  have b72 : v 72 := u2x0 h.g8.c732 (neg2 b63)
  have b57 : v 57 := u2x0 h.g7.c594 (neg2 b63)
  have b81 : ¬ v 81 := u3x1 h.g7.c619 (neg2 b68) b33
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b276 : ¬ v 276 := u3x0 h.g15.c1302 (neg2 b75) b33
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b375 : ¬ v 375 := u15x0 (d15255 v h) (neg2 b27) b29 b5 (neg2 b136) b60 (neg2 b508) (neg2 b75) (neg2 b68) b6 b444 b10 b59 b18 b476
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b287 : ¬ v 287 := u3x1 h.g23.c2058 (neg2 b374) b5
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b329 : ¬ v 329 := u5x0 (d10344 v h) b18 b445 b443 b444
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b422 : ¬ v 422 := u2x0 h.g25.c2216 b329
  have b430 : ¬ v 430 := u2x0 h.g25.c2238 b329
  have b438 : ¬ v 438 := u2x0 h.g25.c2260 b329
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b421 : v 421 := u5x4 (d9904 v h) b60 (neg2 b377) b6 b422
  have b429 : v 429 := u5x4 (d9912 v h) b60 (neg2 b379) b10 b430
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b43 : v 43 := u2x1 h.g25.c2215 (neg2 b421)
  have b45 : v 45 := u2x1 h.g25.c2237 (neg2 b429)
  have b477 : v 477 := u16x0 (d15263 v h) (neg2 b45) (neg2 b43) b445 (neg2 b374) b29 (neg2 b2) b79 b60 (neg2 b508) b206 (neg2 b58) b444 b59 b18 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  have b26 : v 26 := u3x2 h.g28.c2436 (neg2 b477) (neg2 b281)
  have b7 : v 7 := u3x2 h.g23.c2059 (neg2 b374) (neg2 b293)
  have b8 : v 8 := u3x2 h.g24.c2185 (neg2 b413) (neg2 b293)
  have b28 : ¬ v 28 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b25)
  have b41 : ¬ v 41 := u4x2 h.g5.c450 (neg2 b25) (neg2 b27) (neg2 b43)
  have b1 : ¬ v 1 := u4x0 h.g0.c57 (neg2 b2) (neg2 b25) (neg2 b26)
  have b82 : ¬ v 82 := u3x1 h.g7.c620 (neg2 b68) b41
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b207 : ¬ v 207 := u6x0 (d15264 v h) (neg2 b477) b445 (neg2 b136) b443 b444
  have b208 : v 208 := u6x3 (d10511 v h) b476 b475 (neg2 b508) b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b243 : ¬ v 243 := u5x2 (d10494 v h) b476 b475 (neg2 b508) (neg2 b208)
  have b173 : ¬ v 173 := u6x5 (d10351 v h) b445 b443 b444 (neg2 b477) (neg2 b208)
  have b582 : v 582 := u6x2 (d10208 v h) b28 (neg2 b293) b579 (neg2 b94) b580
  have b297 : ¬ v 297 := u3x0 h.g16.c1458 (neg2 b94) b28
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b172 : v 172 := u3x1 (d10330 v h) (neg2 b136) b173
  have b359 : v 359 := u2x1 h.g35.c3114 (neg2 b582)
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b23 : v 23 := u5x0 (d10348 v h) (neg2 b359) b445 b443 b444
  have b20 : ¬ v 20 := u13x0 (d15265 v h) (neg2 b23) (neg2 b86) b280 (neg2 b208) b277 (neg2 b8) b438 (neg2 b275) (neg2 b3) b60 b276 (neg2 b381)
  have b298 : v 298 := u7x2 (d10031 v h) b20 (neg2 b86) b295 (neg2 b293) b297 b294
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b100 : ¬ v 100 := u3x1 h.g16.c1464 (neg2 b298) b20
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b183 : ¬ v 183 := u2x0 h.g10.c940 b93
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b177 : v 177 := u6x3 (d9833 v h) (neg2 b58) (neg2 b57) b179 b5 b178
  have b182 : v 182 := u6x4 (d9836 v h) b79 (neg2 b72) b184 b183 b6
  have b11 : v 11 := u2x1 h.g10.c925 (neg2 b177)
  have b12 : v 12 := u2x1 h.g10.c939 (neg2 b182)
  exact u4x4 h.g0.c20 (neg2 b7) (neg2 b11) (neg2 b8) (neg2 b12)

theorem d15267 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ ¬ v 94 ∨ v 27 ∨ v 580 ∨ v 5 ∨ v 60 ∨ ¬ v 58 ∨ v 6 ∨ v 444 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b335 : ¬ v 335 := u5x0 (d10366 v h) b27 b477 b476 b475
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b445 : v 445 := u4x1 (d10342 v h) b335 b443 b444
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b281 : ¬ v 281 := u3x1 h.g26.c2310 (neg2 b445) b18
  have b413 : ¬ v 413 := u3x0 h.g24.c2184 (neg2 b287) b6
  have b374 : ¬ v 374 := u3x0 h.g23.c2058 (neg2 b287) b5
  have b582 : v 582 := u6x2 (d10212 v h) b27 (neg2 b287) b579 (neg2 b94) b580
  have b425 : ¬ v 425 := u2x0 h.g25.c2224 b281
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b359 : v 359 := u2x1 h.g35.c3114 (neg2 b582)
  have b8 : v 8 := u5x2 (d9908 v h) b60 (neg2 b378) b426 b425
  have b7 : v 7 := u3x2 h.g23.c2067 (neg2 b375) (neg2 b341)
  exact u5x5 (d15254 v h) (neg2 b359) (neg2 b8) (neg2 b7) (neg2 b414) (neg2 b375)

theorem d15268 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 5 ∨ ¬ v 136 ∨ v 60 ∨ ¬ v 508 ∨ ¬ v 68 ∨ v 6 ∨ v 444 ∨ v 10 ∨ v 33 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b74 : v 74 := u2x0 h.g11.c1008 (neg2 b63)
  have b81 : ¬ v 81 := u3x1 h.g7.c619 (neg2 b68) b33
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b580 : ¬ v 580 := u3x0 h.g35.c3103 (neg2 b63) b29
  have b27 : ¬ v 27 := u14x0 (d15266 v h) b29 b5 (neg2 b136) b60 (neg2 b508) (neg2 b68) b6 b444 b10 b33 b59 b18 b476
  have b207 : ¬ v 207 := u3x0 (d9049 v h) b27 (neg2 b74)
  have b26 : v 26 := u8x0 (d14688 v h) b411 b27 b18 b476 b444 b475 b60
  have b208 : v 208 := u6x3 (d10511 v h) b476 b475 (neg2 b508) b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b477 : v 477 := u11x0 (d15267 v h) (neg2 b94) b27 b580 b5 b60 (neg2 b58) b6 b444 b18 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b287 : ¬ v 287 := u3x1 h.g28.c2437 (neg2 b477) b27
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b375 : ¬ v 375 := u3x0 h.g23.c2066 (neg2 b335) b5
  have b582 : ¬ v 582 := u3x0 h.g35.c3117 (neg2 b335) b27
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b28 : v 28 := u6x0 (d10208 v h) (neg2 b293) b582 b579 (neg2 b94) b580
  have b7 : v 7 := u3x2 h.g23.c2059 (neg2 b374) (neg2 b293)
  exact u4x4 h.g0.c65 (neg2 b2) (neg2 b7) (neg2 b26) (neg2 b28)

theorem d15269 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ ¬ v 86 ∨ v 243 ∨ ¬ v 94 ∨ ¬ v 29 ∨ v 5 ∨ ¬ v 78 ∨ v 60 ∨ ¬ v 63 ∨ v 242 ∨ v 241 ∨ ¬ v 58 ∨ v 6 ∨ v 444 ∨ v 10 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b27 : ¬ v 27 := u8x0 (d15215 v h) (neg2 b29) b60 (neg2 b58) b6 b444 b10 b18
  have b291 : ¬ v 291 := u3x0 h.g16.c1413 (neg2 b94) b27
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b26 : v 26 := u8x0 (d14688 v h) b411 b27 b18 b476 b444 b475 b60
  have b289 : ¬ v 289 := u3x0 h.g16.c1397 (neg2 b78) b6
  have b288 : ¬ v 288 := u2x0 h.g16.c1384 (neg2 b63)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b335 : ¬ v 335 := u5x0 (d10366 v h) b27 b477 b476 b475
  have b580 : v 580 := u11x3 (d15267 v h) b477 (neg2 b94) b27 b5 b60 (neg2 b58) b6 b444 b18 b476
  have b454 : ¬ v 454 := u2x0 h.g26.c2342 b335
  have b462 : ¬ v 462 := u2x0 h.g27.c2364 b335
  have b445 : v 445 := u4x1 (d10342 v h) b335 b443 b444
  have b61 : ¬ v 61 := u3x1 h.g35.c3101 (neg2 b580) b27
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b453 : v 453 := u5x2 (d9928 v h) b61 (neg2 b376) b18 b454
  have b42 : v 42 := u2x1 h.g26.c2341 (neg2 b453)
  have b45 : ¬ v 45 := u4x3 h.g5.c458 (neg2 b26) (neg2 b29) (neg2 b42)
  have b461 : ¬ v 461 := u2x0 h.g27.c2363 b45
  have b103 : ¬ v 103 := u5x0 (d10003 v h) b45 b243 b242 b241
  have b21 : v 21 := u5x2 (d9937 v h) (neg2 b63) (neg2 b379) b461 b462
  have b292 : ¬ v 292 := u2x0 h.g16.c1416 b103
  have b19 : ¬ v 19 := u8x7 (d9527 v h) (neg2 b78) b6 (neg2 b21) b10 b60 b444 b18
  exact u7x7 (d10024 v h) b19 (neg2 b86) b292 b291 b289 b288 (neg2 b287)

theorem d15270 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 136 ∨ v 60 ∨ ¬ v 508 ∨ ¬ v 68 ∨ v 6 ∨ v 444 ∨ v 10 ∨ v 33 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b74 : v 74 := u2x0 h.g11.c1008 (neg2 b63)
  have b81 : ¬ v 81 := u3x1 h.g7.c619 (neg2 b68) b33
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b29 : v 29 := u13x0 (d15268 v h) b5 (neg2 b136) b60 (neg2 b508) (neg2 b68) b6 b444 b10 b33 b59 b18 b476
  have b27 : ¬ v 27 := u8x0 (d15215 v h) (neg2 b29) b60 (neg2 b58) b6 b444 b10 b18
  have b207 : ¬ v 207 := u3x0 (d9049 v h) b27 (neg2 b74)
  have b26 : v 26 := u8x0 (d14688 v h) b411 b27 b18 b476 b444 b475 b60
  have b208 : v 208 := u6x3 (d10511 v h) b476 b475 (neg2 b508) b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b243 : ¬ v 243 := u5x2 (d10494 v h) b476 b475 (neg2 b508) (neg2 b208)
  have b173 : ¬ v 173 := u3x0 h.g10.c908 (neg2 b94) b27
  have b172 : v 172 := u3x1 (d10330 v h) (neg2 b136) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b477 : v 477 := u17x0 (d15269 v h) (neg2 b86) b243 (neg2 b94) (neg2 b29) b5 (neg2 b78) b60 (neg2 b63) b242 b241 (neg2 b58) b6 b444 b10 b18 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b287 : ¬ v 287 := u3x1 h.g28.c2437 (neg2 b477) b27
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b449 : ¬ v 449 := u2x0 h.g26.c2328 b287
  have b453 : ¬ v 453 := u2x0 h.g26.c2339 b287
  have b461 : ¬ v 461 := u2x0 h.g27.c2361 b287
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b390 : ¬ v 390 := u2x0 h.g23.c2091 (neg2 b335)
  have b375 : ¬ v 375 := u3x0 h.g23.c2066 (neg2 b335) b5
  have b582 : ¬ v 582 := u3x0 h.g35.c3117 (neg2 b335) b27
  have b389 : v 389 := u5x4 (d9716 v h) b59 (neg2 b377) b390 b5
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b275 : v 275 := u2x1 h.g23.c2087 (neg2 b389)
  have b7 : v 7 := u3x2 h.g23.c2059 (neg2 b374) (neg2 b293)
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  have b28 : ¬ v 28 := u4x3 h.g0.c65 (neg2 b2) (neg2 b7) (neg2 b26)
  have b580 : v 580 := u6x5 (d10208 v h) b28 (neg2 b293) b582 b579 (neg2 b94)
  have b61 : ¬ v 61 := u3x1 h.g35.c3101 (neg2 b580) b27
  have b454 : v 454 := u5x4 (d9928 v h) b61 (neg2 b376) b453 b18
  have b50 : v 50 := u2x1 h.g26.c2344 (neg2 b454)
  have b53 : ¬ v 53 := u4x3 h.g5.c486 (neg2 b26) (neg2 b29) (neg2 b50)
  have b49 : ¬ v 49 := u4x2 h.g5.c477 (neg2 b25) (neg2 b26) (neg2 b50)
  have b462 : ¬ v 462 := u2x0 h.g27.c2366 b53
  have b450 : ¬ v 450 := u2x0 h.g26.c2333 b49
  have b21 : v 21 := u5x2 (d9937 v h) (neg2 b63) (neg2 b379) b461 b462
  have b17 : v 17 := u4x3 (d9742 v h) b61 b449 b450
  exact u4x4 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b25) (neg2 b29)

theorem d15271 (v : Nat → Prop) (h : Inputs v) : ¬ v 414 ∨ v 477 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 ∨ v 475 ∨ v 10 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b8 : v 8 := u3x2 h.g25.c2193 (neg2 b414) (neg2 b341)
  have b26 : v 26 := u5x0 (d10361 v h) (neg2 b329) b477 b476 b475
  have b27 : v 27 := u6x1 (d6855 v h) b10 (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  exact u4x4 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26) (neg2 b27)

theorem d15272 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ v 29 ∨ ¬ v 5 ∨ ¬ v 136 ∨ v 60 ∨ ¬ v 508 ∨ v 206 ∨ ¬ v 68 ∨ v 6 ∨ v 444 ∨ v 10 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b79 : ¬ v 79 := u3x1 h.g8.c755 (neg2 b136) b18
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b414 : ¬ v 414 := u8x0 (d15271 v h) b477 (neg2 b5) (neg2 b3) (neg2 b2) b475 b10 b476
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b375 : ¬ v 375 := u5x4 (d10499 v h) b414 b411 (neg2 b68) (neg2 b136)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b445 : ¬ v 445 := u3x0 h.g26.c2310 (neg2 b281) b18
  have b329 : ¬ v 329 := u5x3 (d5657 v h) b18 b444 b443 (neg2 b281)
  have b422 : ¬ v 422 := u2x0 h.g25.c2216 b329
  have b430 : ¬ v 430 := u2x0 h.g25.c2238 b329
  have b421 : v 421 := u5x4 (d9904 v h) b60 (neg2 b377) b6 b422
  have b429 : v 429 := u5x4 (d9912 v h) b60 (neg2 b379) b10 b430
  have b43 : v 43 := u2x1 h.g25.c2215 (neg2 b421)
  have b45 : v 45 := u2x1 h.g25.c2237 (neg2 b429)
  exact u16x16 (d15263 v h) b477 (neg2 b45) (neg2 b43) b445 (neg2 b374) b29 (neg2 b2) b79 b60 (neg2 b508) b206 (neg2 b58) b444 b59 b18 b476

theorem d15273 (v : Nat → Prop) (h : Inputs v) : ¬ v 329 ∨ ¬ v 477 ∨ v 552 ∨ v 580 ∨ ¬ v 5 ∨ ¬ v 2 ∨ v 60 ∨ ¬ v 508 ∨ ¬ v 75 ∨ v 579 ∨ v 551 ∨ v 547 ∨ ¬ v 379 ∨ v 443 ∨ v 475 ∨ ¬ v 378 ∨ v 575 ∨ ¬ v 377 ∨ v 6 ∨ v 444 ∨ v 10 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b552 : ¬ v 552 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b551 : ¬ v 551 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b550 : ¬ v 550 := u3x0 h.g32.c2778 (neg2 b329) b18
  have b445 : v 445 := u5x2 (d10344 v h) (neg2 b329) b18 b443 b444
  have b281 : ¬ v 281 := u5x4 (d5657 v h) b18 b444 b443 (neg2 b329)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b20 : v 20 := u3x2 h.g26.c2311 (neg2 b445) (neg2 b293)
  have b421 : ¬ v 421 := u2x0 h.g25.c2213 b281
  have b429 : ¬ v 429 := u2x0 h.g25.c2235 b281
  have b27 : v 27 := u3x2 h.g28.c2437 (neg2 b477) (neg2 b287)
  have b422 : v 422 := u5x3 (d9904 v h) b60 (neg2 b377) b6 b421
  have b430 : v 430 := u5x3 (d9912 v h) b60 (neg2 b379) b10 b429
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b51 : v 51 := u2x1 h.g25.c2218 (neg2 b422)
  have b53 : v 53 := u2x1 h.g25.c2240 (neg2 b430)
  have b554 : ¬ v 554 := u3x0 h.g32.c2819 (neg2 b329) b26
  have b582 : ¬ v 582 := u3x0 h.g35.c3116 (neg2 b329) b26
  have b52 : ¬ v 52 := u11x0 (d15253 v h) (neg2 b20) (neg2 b53) (neg2 b51) (neg2 b287) b550 b578 (neg2 b63) (neg2 b75) b547 b575
  have b394 : ¬ v 394 := u2x0 h.g23.c2103 b52
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b28 : ¬ v 28 := u4x3 h.g0.c70 (neg2 b5) (neg2 b7) (neg2 b27)
  have b94 : ¬ v 94 := u6x4 (d10208 v h) b28 (neg2 b293) b582 b579 b580
  have b87 : ¬ v 87 := u6x5 (d10152 v h) b28 (neg2 b293) b554 b552 b551
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b207 : ¬ v 207 := u2x0 h.g12.c1036 b87
  exact u6x6 (d10511 v h) b476 b475 (neg2 b508) b208 b207 b206

theorem d15274 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ ¬ v 5 ∨ ¬ v 136 ∨ v 60 ∨ ¬ v 508 ∨ ¬ v 75 ∨ ¬ v 68 ∨ v 6 ∨ v 444 ∨ v 10 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b551 : ¬ v 551 := u2x0 h.g32.c2786 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b580 : ¬ v 580 := u3x0 h.g35.c3103 (neg2 b63) b29
  have b552 : ¬ v 552 := u3x0 h.g32.c2806 (neg2 b63) b29
  have b477 : v 477 := u14x0 (d15272 v h) b29 (neg2 b5) (neg2 b136) b60 (neg2 b508) b206 (neg2 b68) b6 b444 b10 b59 b18 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b329 : ¬ v 329 := u24x0 (d15273 v h) (neg2 b477) b552 b580 (neg2 b5) (neg2 b2) b60 (neg2 b508) (neg2 b75) b579 b551 b547 (neg2 b379) b443 b475 (neg2 b378) b575 (neg2 b377) b6 b444 b10 b59 b18 b476
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b426 : ¬ v 426 := u2x0 h.g25.c2227 b329
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b8 : v 8 := u5x2 (d9908 v h) b60 (neg2 b378) b426 b425
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b27 : v 27 := u6x1 (d6855 v h) b10 (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b26 : v 26 := u3x2 h.g28.c2436 (neg2 b477) (neg2 b281)
  exact u4x4 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26) (neg2 b27)

theorem d15275 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ v 27 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 ∨ v 60 ∨ v 443 ∨ v 475 ∨ v 411 ∨ v 6 ∨ v 444 ∨ v 10 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b414 : ¬ v 414 := u8x0 (d15271 v h) b477 (neg2 b5) (neg2 b3) (neg2 b2) b475 b10 b476
  have b335 : ¬ v 335 := u5x0 (d10366 v h) b27 b477 b476 b475
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b445 : v 445 := u4x1 (d10342 v h) b335 b443 b444
  have b287 : ¬ v 287 := u3x1 h.g24.c2184 (neg2 b413) b6
  exact u2x2 h.g26.c2308 (neg2 b445) b287

theorem d15276 (v : Nat → Prop) (h : Inputs v) : v 60 ∨ ¬ v 68 ∨ v 6 ∨ v 444 ∨ v 4 ∨ v 10 ∨ v 33 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : ¬ v 60 := fun z => rejected (Or.inl z)
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b508 : v 508 := u10x0 (d15246 v h) (neg2 b68) b6 b444 b4 b10 b33 b59 b18 b476
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b81 : ¬ v 81 := u3x1 h.g7.c619 (neg2 b68) b33
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b85 : ¬ v 85 := u8x5 (d14960 v h) b6 (neg2 b377) b4 b444 b544 b18 b60
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b136 : v 136 := u4x2 (d10384 v h) (neg2 b63) b137 b138
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b5 : v 5 := u12x0 (d15270 v h) (neg2 b136) b60 (neg2 b508) (neg2 b68) b6 b444 b10 b33 b59 b18 b476
  have b29 : v 29 := u13x0 (d15274 v h) (neg2 b5) (neg2 b136) b60 (neg2 b508) (neg2 b75) (neg2 b68) b6 b444 b10 b59 b18 b476
  have b27 : ¬ v 27 := u8x0 (d15215 v h) (neg2 b29) b60 (neg2 b58) b6 b444 b10 b18
  have b8 : ¬ v 8 := u6x2 (d6855 v h) b10 b27 (neg2 b5) (neg2 b3) (neg2 b2)
  have b477 : v 477 := u13x0 (d15275 v h) b27 (neg2 b5) (neg2 b3) (neg2 b2) b60 b443 b475 b411 b6 b444 b10 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b287 : ¬ v 287 := u3x1 h.g28.c2437 (neg2 b477) b27
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b329 : ¬ v 329 := u5x0 (d10344 v h) b18 b445 b443 b444
  exact u2x2 h.g25.c2227 (neg2 b426) b329

theorem d15277 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 444 ∨ v 4 ∨ v 10 ∨ v 33 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b68 : v 68 := u9x0 (d15207 v h) b6 b444 b4 b10 b33 b18 b69 b476
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b508 : v 508 := u10x0 (d15246 v h) (neg2 b68) b6 b444 b4 b10 b33 b59 b18 b476
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b60 : v 60 := u10x0 (d15276 v h) (neg2 b68) b6 b444 b4 b10 b33 b59 b18 b476
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b329 : ¬ v 329 := u9x0 (d8351 v h) b544 b6 b444 b443 b4 b543 (neg2 b85) b18
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b413 : v 413 := u5x3 (d10426 v h) (neg2 b63) b10 b414 b411
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b445 : ¬ v 445 := u3x0 h.g26.c2310 (neg2 b281) b18
  have b546 : v 546 := u6x2 (d10140 v h) (neg2 b281) b4 b544 b543 (neg2 b85)
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  exact u3x3 h.g31.c2738 (neg2 b546) (neg2 b335) b6

theorem d15278 (v : Nat → Prop) (h : Inputs v) : ¬ v 445 ∨ v 477 ∨ v 580 ∨ v 5 ∨ v 60 ∨ ¬ v 508 ∨ v 206 ∨ ¬ v 58 ∨ ¬ v 6 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inl z))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b74 : v 74 := u2x0 h.g11.c1008 (neg2 b63)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b281 : ¬ v 281 := u3x1 h.g26.c2310 (neg2 b445) b18
  have b389 : ¬ v 389 := u2x0 h.g23.c2088 (neg2 b287)
  have b374 : ¬ v 374 := u3x0 h.g23.c2058 (neg2 b287) b5
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b425 : ¬ v 425 := u2x0 h.g25.c2224 b281
  have b390 : v 390 := u5x2 (d9716 v h) b59 (neg2 b377) b5 b389
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b8 : v 8 := u5x2 (d9908 v h) b60 (neg2 b378) b426 b425
  have b323 : v 323 := u2x1 h.g23.c2090 (neg2 b390)
  have b7 : v 7 := u3x2 h.g23.c2067 (neg2 b375) (neg2 b341)
  have b3 : v 3 := u4x0 (d10605 v h) b413 b60 (neg2 b323)
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b359 : ¬ v 359 := u5x0 (d15254 v h) (neg2 b8) (neg2 b7) (neg2 b414) (neg2 b375)
  have b27 : ¬ v 27 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b25)
  have b582 : ¬ v 582 := u2x0 h.g35.c3114 b359
  have b207 : ¬ v 207 := u3x0 (d9049 v h) b27 (neg2 b74)
  have b94 : ¬ v 94 := u6x4 (d10212 v h) b27 (neg2 b287) b582 b579 b580
  have b208 : v 208 := u6x3 (d10511 v h) b476 b475 (neg2 b508) b207 b206
  exact u2x2 h.g12.c1043 (neg2 b208) b94

theorem d15279 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ v 29 ∨ v 5 ∨ v 60 ∨ ¬ v 508 ∨ v 206 ∨ ¬ v 68 ∨ ¬ v 6 ∨ v 444 ∨ v 4 ∨ v 10 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b580 : ¬ v 580 := u3x0 h.g35.c3103 (neg2 b63) b29
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b73 : v 73 := u2x0 h.g10.c870 (neg2 b63)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b445 : ¬ v 445 := u12x0 (d15278 v h) b477 b580 b5 b60 (neg2 b508) b206 (neg2 b58) (neg2 b6) b59 b18 b476
  have b329 : ¬ v 329 := u5x0 (d10344 v h) b18 b445 b443 b444
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b20 : v 20 := u5x1 (d10346 v h) (neg2 b341) b445 b443 b444
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b430 : ¬ v 430 := u2x0 h.g25.c2238 b329
  have b390 : ¬ v 390 := u2x0 h.g23.c2091 (neg2 b335)
  have b375 : ¬ v 375 := u3x0 h.g23.c2066 (neg2 b335) b5
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b429 : v 429 := u5x4 (d9912 v h) b60 (neg2 b379) b10 b430
  have b389 : v 389 := u5x4 (d9716 v h) b59 (neg2 b377) b390 b5
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b45 : v 45 := u2x1 h.g25.c2237 (neg2 b429)
  have b275 : v 275 := u2x1 h.g23.c2087 (neg2 b389)
  have b43 : v 43 := u2x1 h.g23.c2089 (neg2 b389)
  have b2 : v 2 := u3x2 h.g23.c2057 (neg2 b374) (neg2 b281)
  have b3 : v 3 := u3x2 h.g24.c2183 (neg2 b413) (neg2 b275)
  have b79 : v 79 := u16x7 (d15263 v h) b477 (neg2 b45) (neg2 b43) b445 (neg2 b374) b29 (neg2 b2) b60 (neg2 b508) b206 (neg2 b58) b444 b59 b18 b476
  have b136 : ¬ v 136 := u3x0 h.g8.c755 (neg2 b79) b18
  have b17 : v 17 := u3x2 h.g7.c617 (neg2 b68) (neg2 b79)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  exact u8x8 (d13505 v h) b544 b8 (neg2 b378) b476 b475 b4 (neg2 b85) b60

theorem d15280 (v : Nat → Prop) (h : Inputs v) : ¬ v 445 ∨ ¬ v 477 ∨ v 552 ∨ v 580 ∨ v 5 ∨ v 60 ∨ ¬ v 508 ∨ ¬ v 75 ∨ v 579 ∨ v 551 ∨ v 547 ∨ ¬ v 379 ∨ v 475 ∨ v 411 ∨ ¬ v 378 ∨ v 575 ∨ ¬ v 377 ∨ ¬ v 6 ∨ v 10 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b552 : ¬ v 552 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b551 : ¬ v 551 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b281 : ¬ v 281 := u3x1 h.g26.c2310 (neg2 b445) b18
  have b20 : v 20 := u3x2 h.g26.c2311 (neg2 b445) (neg2 b293)
  have b389 : ¬ v 389 := u2x0 h.g23.c2088 (neg2 b287)
  have b27 : v 27 := u3x2 h.g28.c2437 (neg2 b477) (neg2 b287)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b429 : ¬ v 429 := u2x0 h.g25.c2235 b281
  have b390 : v 390 := u5x2 (d9716 v h) b59 (neg2 b377) b5 b389
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b430 : v 430 := u5x3 (d9912 v h) b60 (neg2 b379) b10 b429
  have b51 : v 51 := u2x1 h.g23.c2092 (neg2 b390)
  have b323 : v 323 := u2x1 h.g23.c2090 (neg2 b390)
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b53 : v 53 := u2x1 h.g25.c2240 (neg2 b430)
  have b3 : v 3 := u4x0 (d10605 v h) b413 b60 (neg2 b323)
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b550 : ¬ v 550 := u3x0 h.g32.c2778 (neg2 b329) b18
  have b52 : ¬ v 52 := u11x0 (d15253 v h) (neg2 b20) (neg2 b53) (neg2 b51) (neg2 b287) b550 b578 (neg2 b63) (neg2 b75) b547 b575
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b426 : ¬ v 426 := u2x0 h.g25.c2229 b52
  have b582 : ¬ v 582 := u3x0 h.g35.c3115 (neg2 b323) b25
  have b554 : ¬ v 554 := u3x0 h.g32.c2818 (neg2 b323) b25
  have b8 : v 8 := u5x2 (d9908 v h) b60 (neg2 b378) b426 b425
  have b28 : ¬ v 28 := u4x3 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b27)
  have b94 : ¬ v 94 := u6x4 (d10208 v h) b28 (neg2 b293) b582 b579 b580
  have b87 : ¬ v 87 := u6x5 (d10152 v h) b28 (neg2 b293) b554 b552 b551
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b207 : ¬ v 207 := u2x0 h.g12.c1036 b87
  exact u6x6 (d10511 v h) b476 b475 (neg2 b508) b208 b207 b206

theorem d15281 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 5 ∨ v 60 ∨ ¬ v 508 ∨ ¬ v 75 ∨ ¬ v 68 ∨ ¬ v 6 ∨ v 444 ∨ v 4 ∨ v 10 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b74 : v 74 := u2x0 h.g11.c1008 (neg2 b63)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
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
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b580 : ¬ v 580 := u3x0 h.g35.c3103 (neg2 b63) b29
  have b552 : ¬ v 552 := u3x0 h.g32.c2806 (neg2 b63) b29
  have b477 : v 477 := u14x0 (d15279 v h) b29 b5 b60 (neg2 b508) b206 (neg2 b68) (neg2 b6) b444 b4 b10 b59 b18 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b445 : ¬ v 445 := u22x0 (d15280 v h) (neg2 b477) b552 b580 b5 b60 (neg2 b508) (neg2 b75) b579 b551 b547 (neg2 b379) b475 b411 (neg2 b378) b575 (neg2 b377) (neg2 b6) b10 b59 b18 b476
  have b329 : ¬ v 329 := u5x0 (d10344 v h) b18 b445 b443 b444
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b426 : ¬ v 426 := u2x0 h.g25.c2227 b329
  have b390 : ¬ v 390 := u2x0 h.g23.c2091 (neg2 b335)
  have b375 : ¬ v 375 := u3x0 h.g23.c2066 (neg2 b335) b5
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b8 : v 8 := u5x2 (d9908 v h) b60 (neg2 b378) b426 b425
  have b389 : v 389 := u5x4 (d9716 v h) b59 (neg2 b377) b390 b5
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b275 : v 275 := u2x1 h.g23.c2087 (neg2 b389)
  have b7 : v 7 := u3x2 h.g23.c2059 (neg2 b374) (neg2 b293)
  have b3 : v 3 := u3x2 h.g24.c2183 (neg2 b413) (neg2 b275)
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  have b311 : ¬ v 311 := u5x0 (d15257 v h) (neg2 b7) (neg2 b8) (neg2 b413) (neg2 b374)
  have b27 : ¬ v 27 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b25)
  have b207 : ¬ v 207 := u3x0 (d9049 v h) b27 (neg2 b74)
  have b582 : ¬ v 582 := u3x0 h.g35.c3117 (neg2 b335) b27
  have b208 : v 208 := u6x3 (d10511 v h) b476 b475 (neg2 b508) b207 b206
  have b94 : ¬ v 94 := u5x3 (d10207 v h) b311 b582 b579 b580
  exact u2x2 h.g12.c1043 (neg2 b208) b94

theorem d15282 (v : Nat → Prop) (h : Inputs v) : ¬ v 445 ∨ v 477 ∨ ¬ v 29 ∨ v 5 ∨ v 60 ∨ ¬ v 508 ∨ ¬ v 68 ∨ ¬ v 6 ∨ v 10 ∨ v 33 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b74 : v 74 := u2x0 h.g11.c1008 (neg2 b63)
  have b288 : ¬ v 288 := u2x0 h.g16.c1384 (neg2 b63)
  have b81 : ¬ v 81 := u3x1 h.g7.c619 (neg2 b68) b33
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b324 : ¬ v 324 := u3x0 h.g19.c1674 (neg2 b75) b33
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b281 : ¬ v 281 := u3x1 h.g26.c2310 (neg2 b445) b18
  have b580 : v 580 := u12x2 (d15278 v h) (neg2 b445) b477 b5 b60 (neg2 b508) b206 (neg2 b58) (neg2 b6) b59 b18 b476
  have b389 : ¬ v 389 := u2x0 h.g23.c2088 (neg2 b287)
  have b374 : ¬ v 374 := u3x0 h.g23.c2058 (neg2 b287) b5
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b425 : ¬ v 425 := u2x0 h.g25.c2224 b281
  have b429 : ¬ v 429 := u2x0 h.g25.c2235 b281
  have b390 : v 390 := u5x2 (d9716 v h) b59 (neg2 b377) b5 b389
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b8 : v 8 := u5x2 (d9908 v h) b60 (neg2 b378) b426 b425
  have b430 : v 430 := u5x3 (d9912 v h) b60 (neg2 b379) b10 b429
  have b51 : v 51 := u2x1 h.g23.c2092 (neg2 b390)
  have b335 : ¬ v 335 := u2x1 h.g23.c2091 (neg2 b390)
  have b323 : v 323 := u2x1 h.g23.c2090 (neg2 b390)
  have b7 : v 7 := u3x2 h.g23.c2067 (neg2 b375) (neg2 b341)
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b53 : v 53 := u2x1 h.g25.c2240 (neg2 b430)
  have b52 : ¬ v 52 := u4x3 h.g3.c294 (neg2 b6) (neg2 b8) (neg2 b51)
  have b454 : ¬ v 454 := u2x0 h.g26.c2342 b335
  have b3 : v 3 := u4x0 (d10605 v h) b413 b60 (neg2 b323)
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b1 : ¬ v 1 := u4x0 h.g0.c3 (neg2 b7) (neg2 b3) (neg2 b8)
  have b26 : v 26 := u5x0 (d10361 v h) (neg2 b329) b477 b476 b475
  have b27 : ¬ v 27 := u4x0 h.g5.c491 (neg2 b29) (neg2 b51) (neg2 b53)
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b207 : ¬ v 207 := u3x0 (d9049 v h) b27 (neg2 b74)
  have b61 : ¬ v 61 := u3x1 h.g35.c3101 (neg2 b580) b27
  have b208 : v 208 := u6x3 (d10511 v h) b476 b475 (neg2 b508) b207 b206
  have b453 : v 453 := u5x2 (d9928 v h) b61 (neg2 b376) b18 b454
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b243 : ¬ v 243 := u5x2 (d10494 v h) b476 b475 (neg2 b508) (neg2 b208)
  have b97 : ¬ v 97 := u3x1 h.g12.c1049 (neg2 b208) b52
  have b42 : v 42 := u2x1 h.g26.c2341 (neg2 b453)
  have b291 : ¬ v 291 := u3x0 h.g16.c1413 (neg2 b94) b27
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b327 : ¬ v 327 := u2x0 h.g19.c1691 b97
  have b45 : ¬ v 45 := u4x3 h.g5.c458 (neg2 b26) (neg2 b29) (neg2 b42)
  have b41 : ¬ v 41 := u4x2 h.g5.c449 (neg2 b25) (neg2 b26) (neg2 b42)
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b89 : ¬ v 89 := u7x1 (d10069 v h) b41 b328 b325 b324 b327 (neg2 b323)
  have b103 : ¬ v 103 := u5x0 (d10003 v h) b45 b243 b242 b241
  have b292 : v 292 := u6x1 (d10021 v h) b89 b291 b289 b288 (neg2 b287)
  exact u2x2 h.g16.c1416 (neg2 b292) b103

theorem d15283 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ ¬ v 29 ∨ v 5 ∨ v 60 ∨ ¬ v 508 ∨ ¬ v 68 ∨ ¬ v 6 ∨ v 444 ∨ v 10 ∨ v 33 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b445 : ¬ v 445 := u13x0 (d15282 v h) b477 (neg2 b29) b5 b60 (neg2 b508) (neg2 b68) (neg2 b6) b10 b33 b59 b18 b476
  have b329 : ¬ v 329 := u5x0 (d10344 v h) b18 b445 b443 b444
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b430 : ¬ v 430 := u2x0 h.g25.c2238 b329
  have b390 : ¬ v 390 := u2x0 h.g23.c2091 (neg2 b335)
  have b27 : v 27 := u5x1 (d10366 v h) (neg2 b335) b477 b476 b475
  have b429 : v 429 := u5x4 (d9912 v h) b60 (neg2 b379) b10 b430
  have b389 : v 389 := u5x4 (d9716 v h) b59 (neg2 b377) b390 b5
  have b45 : v 45 := u2x1 h.g25.c2237 (neg2 b429)
  have b43 : v 43 := u2x1 h.g23.c2089 (neg2 b389)
  exact u4x4 h.g5.c463 (neg2 b27) (neg2 b29) (neg2 b43) (neg2 b45)

theorem d15284 (v : Nat → Prop) (h : Inputs v) : ¬ v 445 ∨ ¬ v 477 ∨ ¬ v 29 ∨ v 5 ∨ v 60 ∨ ¬ v 58 ∨ v 10 ∨ v 59 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b281 : ¬ v 281 := u3x1 h.g26.c2310 (neg2 b445) b18
  have b389 : ¬ v 389 := u2x0 h.g23.c2088 (neg2 b287)
  have b27 : v 27 := u3x2 h.g28.c2437 (neg2 b477) (neg2 b287)
  have b429 : ¬ v 429 := u2x0 h.g25.c2235 b281
  have b390 : v 390 := u5x2 (d9716 v h) b59 (neg2 b377) b5 b389
  have b430 : v 430 := u5x3 (d9912 v h) b60 (neg2 b379) b10 b429
  have b51 : v 51 := u2x1 h.g23.c2092 (neg2 b390)
  have b53 : v 53 := u2x1 h.g25.c2240 (neg2 b430)
  exact u4x4 h.g5.c491 (neg2 b27) (neg2 b29) (neg2 b51) (neg2 b53)

theorem d15285 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 60 ∨ ¬ v 508 ∨ ¬ v 68 ∨ ¬ v 6 ∨ v 444 ∨ v 4 ∨ v 10 ∨ v 33 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b74 : v 74 := u2x0 h.g11.c1008 (neg2 b63)
  have b81 : ¬ v 81 := u3x1 h.g7.c619 (neg2 b68) b33
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b276 : ¬ v 276 := u3x0 h.g15.c1302 (neg2 b75) b33
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b29 : v 29 := u13x0 (d15281 v h) b5 b60 (neg2 b508) (neg2 b75) (neg2 b68) (neg2 b6) b444 b4 b10 b59 b18 b476
  have b477 : v 477 := u13x0 (d15283 v h) (neg2 b29) b5 b60 (neg2 b508) (neg2 b68) (neg2 b6) b444 b10 b33 b59 b18 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b445 : ¬ v 445 := u9x0 (d15284 v h) (neg2 b477) (neg2 b29) b5 b60 (neg2 b58) b10 b59 b18
  have b329 : ¬ v 329 := u5x0 (d10344 v h) b18 b445 b443 b444
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b426 : ¬ v 426 := u2x0 h.g25.c2227 b329
  have b430 : ¬ v 430 := u2x0 h.g25.c2238 b329
  have b390 : ¬ v 390 := u2x0 h.g23.c2091 (neg2 b335)
  have b375 : ¬ v 375 := u3x0 h.g23.c2066 (neg2 b335) b5
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b8 : v 8 := u5x2 (d9908 v h) b60 (neg2 b378) b426 b425
  have b429 : v 429 := u5x4 (d9912 v h) b60 (neg2 b379) b10 b430
  have b389 : v 389 := u5x4 (d9716 v h) b59 (neg2 b377) b390 b5
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b45 : v 45 := u2x1 h.g25.c2237 (neg2 b429)
  have b275 : v 275 := u2x1 h.g23.c2087 (neg2 b389)
  have b43 : v 43 := u2x1 h.g23.c2089 (neg2 b389)
  have b7 : v 7 := u3x2 h.g23.c2059 (neg2 b374) (neg2 b293)
  have b3 : v 3 := u3x2 h.g24.c2183 (neg2 b413) (neg2 b275)
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  have b27 : ¬ v 27 := u4x0 h.g5.c463 (neg2 b29) (neg2 b43) (neg2 b45)
  have b44 : ¬ v 44 := u4x3 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b43)
  have b1 : ¬ v 1 := u4x0 h.g0.c3 (neg2 b7) (neg2 b3) (neg2 b8)
  have b207 : ¬ v 207 := u3x0 (d9049 v h) b27 (neg2 b74)
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b208 : v 208 := u6x3 (d10511 v h) b476 b475 (neg2 b508) b207 b206
  have b243 : ¬ v 243 := u5x2 (d10494 v h) b476 b475 (neg2 b508) (neg2 b208)
  have b173 : ¬ v 173 := u6x5 (d10351 v h) b445 b443 b444 (neg2 b477) (neg2 b208)
  have b96 : ¬ v 96 := u3x1 h.g12.c1048 (neg2 b208) b44
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b172 : v 172 := u3x1 (d10333 v h) b5 b173
  have b279 : ¬ v 279 := u2x0 h.g15.c1319 b96
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b17 : v 17 := u7x0 (d10009 v h) (neg2 b86) b280 b277 b276 b279 (neg2 b275)
  have b21 : ¬ v 21 := u4x1 h.g3.c312 (neg2 b17) (neg2 b25) (neg2 b29)
  have b20 : ¬ v 20 := u4x3 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b17)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  exact u9x9 (d6282 v h) b548 b444 b475 (neg2 b86) b547 b443 b20 b476 b19

theorem d15286 (v : Nat → Prop) (h : Inputs v) : ¬ v 137 ∨ ¬ v 275 ∨ v 546 ∨ ¬ v 8 ∨ ¬ v 414 ∨ ¬ v 445 ∨ v 544 ∨ ¬ v 508 ∨ ¬ v 75 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b546 : ¬ v 546 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b17 : v 17 := u3x2 h.g26.c2309 (neg2 b445) (neg2 b275)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b172 : ¬ v 172 := u4x1 h.g41.c3724 (neg2 b137) (neg2 b414) (neg2 b445)
  have b3 : v 3 := u5x0 (d10476 v h) (neg2 b275) b546 b544 (neg2 b85)
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b20 : ¬ v 20 := u4x3 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b17)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u6x0 (d13048 v h) (neg2 b508) b476 b207 (neg2 b173) b206
  exact u3x3 h.g12.c1046 (neg2 b208) (neg2 b93) b20

theorem d15287 (v : Nat → Prop) (h : Inputs v) : ¬ v 445 ∨ v 477 ∨ ¬ v 5 ∨ v 60 ∨ ¬ v 508 ∨ ¬ v 75 ∨ ¬ v 68 ∨ ¬ v 6 ∨ v 4 ∨ v 10 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b281 : ¬ v 281 := u3x1 h.g26.c2310 (neg2 b445) b18
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b425 : ¬ v 425 := u2x0 h.g25.c2224 b281
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b8 : v 8 := u5x2 (d9908 v h) b60 (neg2 b378) b426 b425
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b375 : ¬ v 375 := u5x2 (d7718 v h) (neg2 b341) (neg2 b414) (neg2 b5) (neg2 b6)
  have b546 : ¬ v 546 := u3x0 h.g31.c2737 (neg2 b329) b4
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b137 : ¬ v 137 := u10x0 (d15286 v h) (neg2 b275) b546 (neg2 b8) (neg2 b414) (neg2 b445) b544 (neg2 b508) (neg2 b75) b476
  have b136 : v 136 := u4x2 (d10384 v h) (neg2 b63) b137 b138
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  exact u8x8 (d15271 v h) (neg2 b414) b477 (neg2 b5) (neg2 b3) (neg2 b2) b475 b10 b476

theorem d15288 (v : Nat → Prop) (h : Inputs v) : ¬ v 375 ∨ v 414 ∨ ¬ v 341 ∨ ¬ v 5 ∨ v 60 ∨ v 544 ∨ ¬ v 68 ∨ ¬ v 6 ∨ v 4 ∨ v 138 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inl z))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b136 : ¬ v 136 := u5x3 (d10499 v h) b414 b411 (neg2 b68) (neg2 b375)
  have b137 : v 137 := u5x2 (d10395 v h) (neg2 b413) (neg2 b375) b136 b138
  have b7 : v 7 := u3x2 h.g23.c2067 (neg2 b375) (neg2 b341)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  exact u8x8 (d13505 v h) b544 b8 (neg2 b378) b476 b475 b4 (neg2 b85) b60

theorem d15289 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ v 29 ∨ ¬ v 5 ∨ v 60 ∨ ¬ v 508 ∨ ¬ v 75 ∨ ¬ v 68 ∨ ¬ v 6 ∨ v 444 ∨ v 4 ∨ v 10 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b552 : ¬ v 552 := u3x0 h.g32.c2806 (neg2 b63) b29
  have b580 : ¬ v 580 := u3x0 h.g35.c3103 (neg2 b63) b29
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b551 : ¬ v 551 := u2x0 h.g32.c2786 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b445 : ¬ v 445 := u12x0 (d15287 v h) b477 (neg2 b5) b60 (neg2 b508) (neg2 b75) (neg2 b68) (neg2 b6) b4 b10 b18 b476
  have b329 : ¬ v 329 := u5x0 (d10344 v h) b18 b445 b443 b444
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b582 : ¬ v 582 := u6x0 (d15260 v h) b477 b445 (neg2 b58) b444 b476
  have b554 : ¬ v 554 := u6x0 (d15261 v h) b477 b445 (neg2 b58) b444 b476
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b27 : v 27 := u5x1 (d10366 v h) (neg2 b335) b477 b476 b475
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b375 : ¬ v 375 := u11x0 (d15288 v h) b414 (neg2 b341) (neg2 b5) b60 b544 (neg2 b68) (neg2 b6) b4 b138 b476
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b2 : v 2 := u3x2 h.g23.c2057 (neg2 b374) (neg2 b281)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b94 : ¬ v 94 := u6x4 (d10213 v h) (neg2 b281) b26 b582 b579 b580
  have b87 : ¬ v 87 := u6x5 (d10157 v h) (neg2 b281) b26 b554 b552 b551
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b207 : ¬ v 207 := u2x0 h.g12.c1036 b87
  exact u6x6 (d10511 v h) b476 b475 (neg2 b508) b208 b207 b206

theorem d15290 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ v 275 ∨ ¬ v 3 ∨ ¬ v 2 ∨ v 550 ∨ v 578 ∨ ¬ v 20 ∨ ¬ v 287 ∨ ¬ v 5 ∨ ¬ v 63 ∨ ¬ v 75 ∨ v 547 ∨ ¬ v 379 ∨ ¬ v 378 ∨ v 575 ∨ ¬ v 6 ∨ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b19 : ¬ v 19 := u4x2 h.g2.c182 (neg2 b6) (neg2 b8) (neg2 b20)
  have b9 : ¬ v 9 := u5x0 (d6091 v h) (neg2 b8) (neg2 b2) (neg2 b5) (neg2 b3)
  have b21 : ¬ v 21 := u9x6 (d14566 v h) b275 (neg2 b379) (neg2 b378) (neg2 b63) b9 b7 b59 (neg2 b20)
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  exact u9x9 (d10629 v h) (neg2 b287) b576 b575 b550 b578 b19 (neg2 b75) b548 b547

theorem d15291 (v : Nat → Prop) (h : Inputs v) : ¬ v 375 ∨ v 550 ∨ v 578 ∨ ¬ v 53 ∨ v 413 ∨ ¬ v 20 ∨ ¬ v 287 ∨ ¬ v 477 ∨ v 608 ∨ v 552 ∨ v 580 ∨ ¬ v 5 ∨ v 60 ∨ ¬ v 63 ∨ ¬ v 75 ∨ ¬ v 68 ∨ ¬ v 6 ∨ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inl z))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b552 : ¬ v 552 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b27 : v 27 := u3x2 h.g28.c2437 (neg2 b477) (neg2 b287)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b57 : v 57 := u2x0 h.g7.c594 (neg2 b63)
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b551 : ¬ v 551 := u2x0 h.g32.c2786 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b359 : ¬ v 359 := u5x0 (d7728 v h) (neg2 b414) (neg2 b375) (neg2 b6) (neg2 b5)
  have b2 : v 2 := u3x2 h.g23.c2065 (neg2 b375) (neg2 b329)
  have b3 : v 3 := u4x0 (d10605 v h) b413 b60 (neg2 b323)
  have b582 : ¬ v 582 := u2x0 h.g35.c3114 b359
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b610 : ¬ v 610 := u3x0 h.g38.c3413 (neg2 b329) b26
  have b554 : ¬ v 554 := u3x0 h.g32.c2819 (neg2 b329) b26
  have b275 : ¬ v 275 := u3x1 h.g28.c2435 (neg2 b477) b25
  have b80 : ¬ v 80 := u3x1 h.g7.c618 (neg2 b68) b25
  have b8 : ¬ v 8 := u17x0 (d15290 v h) b275 (neg2 b3) (neg2 b2) b550 b578 (neg2 b20) (neg2 b287) (neg2 b5) (neg2 b63) (neg2 b75) b547 (neg2 b379) (neg2 b378) b575 (neg2 b6) b59
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b21 : ¬ v 21 := u4x1 h.g4.c411 (neg2 b20) (neg2 b52) (neg2 b53)
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  have b19 : v 19 := u9x5 (d10629 v h) (neg2 b287) b576 b575 b550 b578 (neg2 b75) b548 b547
  have b7 : ¬ v 7 := u4x1 h.g0.c42 (neg2 b5) (neg2 b19) (neg2 b20)
  have b28 : ¬ v 28 := u4x3 h.g3.c322 (neg2 b19) (neg2 b20) (neg2 b27)
  have b101 : ¬ v 101 := u6x4 (d10264 v h) b28 (neg2 b293) b610 b608 b607
  have b94 : ¬ v 94 := u6x4 (d10208 v h) b28 (neg2 b293) b582 b579 b580
  have b87 : ¬ v 87 := u6x5 (d10152 v h) b28 (neg2 b293) b554 b552 b551
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  exact u6x6 (d9856 v h) b80 (neg2 b57) b7 b213 b212 b214

theorem d15292 (v : Nat → Prop) (h : Inputs v) : ¬ v 445 ∨ ¬ v 477 ∨ v 608 ∨ v 552 ∨ v 580 ∨ ¬ v 5 ∨ v 60 ∨ ¬ v 63 ∨ ¬ v 75 ∨ ¬ v 68 ∨ ¬ v 6 ∨ v 4 ∨ v 10 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b552 : ¬ v 552 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b600 : ¬ v 600 := u3x0 h.g37.c3318 (neg2 b63) b10
  have b572 : ¬ v 572 := u3x0 h.g34.c3021 (neg2 b63) b10
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b73 : v 73 := u2x0 h.g10.c870 (neg2 b63)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b599 : ¬ v 599 := u2x0 h.g37.c3298 (neg2 b58)
  have b571 : ¬ v 571 := u2x0 h.g34.c3001 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b281 : ¬ v 281 := u3x1 h.g26.c2310 (neg2 b445) b18
  have b20 : v 20 := u3x2 h.g26.c2311 (neg2 b445) (neg2 b293)
  have b27 : v 27 := u3x2 h.g28.c2437 (neg2 b477) (neg2 b287)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b429 : ¬ v 429 := u2x0 h.g25.c2235 b281
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b430 : v 430 := u5x3 (d9912 v h) b60 (neg2 b379) b10 b429
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b53 : v 53 := u2x1 h.g25.c2240 (neg2 b430)
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b550 : ¬ v 550 := u3x0 h.g32.c2778 (neg2 b329) b18
  have b574 : ¬ v 574 := u3x0 h.g34.c3034 (neg2 b329) b4
  have b602 : ¬ v 602 := u3x0 h.g37.c3331 (neg2 b329) b4
  have b375 : ¬ v 375 := u18x0 (d15291 v h) b550 b578 (neg2 b53) b413 (neg2 b20) (neg2 b287) (neg2 b477) b608 b552 b580 (neg2 b5) b60 (neg2 b63) (neg2 b75) (neg2 b68) (neg2 b6) b59
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b7 : v 7 := u3x2 h.g23.c2059 (neg2 b374) (neg2 b293)
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b3 : ¬ v 3 := u4x0 h.g2.c198 (neg2 b6) (neg2 b25) (neg2 b27)
  have b85 : ¬ v 85 := u8x7 (d13343 v h) (neg2 b414) b544 b4 b8 b476 b475 (neg2 b378)
  have b92 : ¬ v 92 := u6x5 (d10193 v h) b8 (neg2 b293) b574 b572 b571
  have b99 : ¬ v 99 := u6x4 (d10249 v h) b8 (neg2 b293) b602 b600 b599
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b147 : ¬ v 147 := u2x0 h.g9.c799 b85
  have b148 : ¬ v 148 := u2x0 h.g9.c802 b92
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  exact u6x6 (d9812 v h) b78 (neg2 b73) b149 b147 b148 b18

theorem d15293 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ ¬ v 5 ∨ v 60 ∨ ¬ v 508 ∨ ¬ v 75 ∨ ¬ v 68 ∨ ¬ v 6 ∨ v 444 ∨ v 4 ∨ v 10 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b580 : ¬ v 580 := u3x0 h.g35.c3103 (neg2 b63) b29
  have b552 : ¬ v 552 := u3x0 h.g32.c2806 (neg2 b63) b29
  have b608 : ¬ v 608 := u3x0 h.g38.c3400 (neg2 b63) b29
  have b477 : v 477 := u13x0 (d15289 v h) b29 (neg2 b5) b60 (neg2 b508) (neg2 b75) (neg2 b68) (neg2 b6) b444 b4 b10 b18 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b445 : ¬ v 445 := u16x0 (d15292 v h) (neg2 b477) b608 b552 b580 (neg2 b5) b60 (neg2 b63) (neg2 b75) (neg2 b68) (neg2 b6) b4 b10 b59 b18 b476
  have b329 : ¬ v 329 := u5x0 (d10344 v h) b18 b445 b443 b444
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b426 : ¬ v 426 := u2x0 h.g25.c2227 b329
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b8 : v 8 := u5x2 (d9908 v h) b60 (neg2 b378) b426 b425
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b374 : ¬ v 374 := u3x0 h.g23.c2059 (neg2 b293) b7
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b136 : ¬ v 136 := u5x3 (d10499 v h) b414 b411 (neg2 b68) (neg2 b375)
  have b137 : v 137 := u5x2 (d10395 v h) (neg2 b413) (neg2 b375) b136 b138
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u6x0 (d13048 v h) (neg2 b508) b476 b207 (neg2 b173) b206
  exact u6x6 (d10351 v h) b445 b443 b444 (neg2 b477) (neg2 b208) (neg2 b173)

theorem d15294 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 3 ∨ ¬ v 275 ∨ ¬ v 45 ∨ ¬ v 281 ∨ ¬ v 335 ∨ ¬ v 20 ∨ v 394 ∨ ¬ v 5 ∨ ¬ v 63 ∨ ¬ v 68 ∨ ¬ v 6 ∨ v 444 ∨ v 59 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b335 : v 335 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b394 : ¬ v 394 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b19 : ¬ v 19 := u4x2 h.g2.c182 (neg2 b6) (neg2 b8) (neg2 b20)
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b393 : v 393 := u5x2 (d9718 v h) b59 (neg2 b378) b394 b7
  have b550 : ¬ v 550 := u3x0 h.g32.c2779 (neg2 b335) b19
  have b44 : v 44 := u2x1 h.g23.c2100 (neg2 b393)
  have b21 : ¬ v 21 := u4x1 h.g4.c383 (neg2 b20) (neg2 b44) (neg2 b45)
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  have b93 : ¬ v 93 := u8x7 (d13446 v h) (neg2 b281) b576 b444 b18 b443 b575 b19
  have b86 : ¬ v 86 := u5x2 (d10477 v h) (neg2 b275) b17 b548 b550
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  exact u3x3 (d10328 v h) (neg2 b68) b172 b173

theorem d15295 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 548 ∨ v 576 ∨ ¬ v 281 ∨ ¬ v 335 ∨ ¬ v 68 ∨ v 444 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inl z))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b335 : v 335 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b550 : ¬ v 550 := u3x0 h.g32.c2779 (neg2 b335) b19
  have b93 : ¬ v 93 := u8x7 (d13446 v h) (neg2 b281) b576 b444 b18 b443 b575 b19
  have b86 : ¬ v 86 := u6x2 (d10147 v h) (neg2 b281) b18 b548 b547 b550
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  exact u3x3 (d10328 v h) (neg2 b68) b172 b173

theorem d15296 (v : Nat → Prop) (h : Inputs v) : ¬ v 353 ∨ ¬ v 19 ∨ v 445 ∨ v 477 ∨ ¬ v 58 ∨ v 444 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b353 : v 353 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b445 : ¬ v 445 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b27 : v 27 := u5x1 (d10366 v h) (neg2 b335) b477 b476 b475
  have b22 : v 22 := u5x0 (d10347 v h) (neg2 b353) b445 b443 b444
  have b30 : v 30 := u5x0 (d10365 v h) (neg2 b353) b477 b476 b475
  exact u4x4 h.g3.c324 (neg2 b19) (neg2 b22) (neg2 b27) (neg2 b30)

theorem d15297 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ ¬ v 5 ∨ v 60 ∨ ¬ v 508 ∨ ¬ v 75 ∨ ¬ v 68 ∨ ¬ v 6 ∨ v 444 ∨ v 4 ∨ v 10 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b445 : ¬ v 445 := u12x0 (d15287 v h) b477 (neg2 b5) b60 (neg2 b508) (neg2 b75) (neg2 b68) (neg2 b6) b4 b10 b18 b476
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b20 : v 20 := u5x1 (d10346 v h) (neg2 b341) b445 b443 b444
  have b329 : ¬ v 329 := u5x0 (d10344 v h) b18 b445 b443 b444
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b430 : ¬ v 430 := u2x0 h.g25.c2238 b329
  have b27 : v 27 := u5x1 (d10366 v h) (neg2 b335) b477 b476 b475
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b375 : ¬ v 375 := u11x0 (d15288 v h) b414 (neg2 b341) (neg2 b5) b60 b544 (neg2 b68) (neg2 b6) b4 b138 b476
  have b429 : v 429 := u5x4 (d9912 v h) b60 (neg2 b379) b10 b430
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b45 : v 45 := u2x1 h.g25.c2237 (neg2 b429)
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b3 : v 3 := u3x2 h.g24.c2183 (neg2 b413) (neg2 b275)
  have b8 : ¬ v 8 := u15x0 (d15294 v h) (neg2 b3) (neg2 b275) (neg2 b45) (neg2 b281) (neg2 b335) (neg2 b20) b394 (neg2 b5) (neg2 b63) (neg2 b68) (neg2 b6) b444 b59 b18
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b21 : ¬ v 21 := u4x1 h.g4.c383 (neg2 b20) (neg2 b44) (neg2 b45)
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  have b19 : v 19 := u8x0 (d15295 v h) b548 b576 (neg2 b281) (neg2 b335) (neg2 b68) b444 b18
  have b17 : ¬ v 17 := u4x2 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b19)
  have b353 : ¬ v 353 := u7x0 (d15296 v h) (neg2 b19) b445 b477 (neg2 b58) b444 b476
  have b550 : ¬ v 550 := u2x0 h.g32.c2776 b353
  have b86 : ¬ v 86 := u6x2 (d10147 v h) (neg2 b281) b18 b548 b547 b550
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b578 : v 578 := u5x3 (d10482 v h) (neg2 b275) b17 b576 (neg2 b93)
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b31 : v 31 := u5x1 (d10364 v h) (neg2 b359) b477 b476 b475
  have b23 : v 23 := u5x0 (d10348 v h) (neg2 b359) b445 b443 b444
  exact u4x4 h.g3.c325 (neg2 b19) (neg2 b23) (neg2 b27) (neg2 b31)

theorem d15298 (v : Nat → Prop) (h : Inputs v) : ¬ v 375 ∨ v 550 ∨ v 578 ∨ ¬ v 53 ∨ ¬ v 329 ∨ v 413 ∨ ¬ v 445 ∨ ¬ v 477 ∨ ¬ v 5 ∨ v 60 ∨ ¬ v 63 ∨ ¬ v 75 ∨ v 547 ∨ ¬ v 379 ∨ ¬ v 378 ∨ v 575 ∨ ¬ v 6 ∨ v 70 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inl z))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b27 : v 27 := u3x2 h.g28.c2437 (neg2 b477) (neg2 b287)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b20 : v 20 := u3x2 h.g26.c2311 (neg2 b445) (neg2 b293)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b2 : v 2 := u3x2 h.g23.c2065 (neg2 b375) (neg2 b329)
  have b3 : v 3 := u4x0 (d10605 v h) b413 b60 (neg2 b323)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b275 : ¬ v 275 := u3x1 h.g28.c2435 (neg2 b477) b25
  have b8 : ¬ v 8 := u17x0 (d15290 v h) b275 (neg2 b3) (neg2 b2) b550 b578 (neg2 b20) (neg2 b287) (neg2 b5) (neg2 b63) (neg2 b75) b547 (neg2 b379) (neg2 b378) b575 (neg2 b6) b59
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b21 : ¬ v 21 := u4x1 h.g4.c411 (neg2 b20) (neg2 b52) (neg2 b53)
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  have b93 : ¬ v 93 := u7x5 (d13191 v h) b578 (neg2 b445) (neg2 b477) (neg2 b27) b575 b576
  have b19 : v 19 := u9x5 (d10629 v h) (neg2 b287) b576 b575 b550 b578 (neg2 b75) b548 b547
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b172 : v 172 := u6x2 (d10514 v h) b69 b70 b173 (neg2 b445) (neg2 b375)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b305 : v 305 := u5x0 (d10143 v h) (neg2 b86) b548 b547 b550
  have b22 : v 22 := u3x2 h.g26.c2313 (neg2 b445) (neg2 b305)
  have b30 : v 30 := u3x2 h.g28.c2439 (neg2 b477) (neg2 b305)
  exact u4x4 h.g3.c324 (neg2 b19) (neg2 b22) (neg2 b27) (neg2 b30)

theorem d15299 (v : Nat → Prop) (h : Inputs v) : ¬ v 445 ∨ ¬ v 477 ∨ ¬ v 29 ∨ ¬ v 5 ∨ v 60 ∨ ¬ v 63 ∨ ¬ v 75 ∨ ¬ v 58 ∨ ¬ v 6 ∨ v 10 ∨ v 18 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b281 : ¬ v 281 := u3x1 h.g26.c2310 (neg2 b445) b18
  have b27 : v 27 := u3x2 h.g28.c2437 (neg2 b477) (neg2 b287)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b417 : ¬ v 417 := u2x0 h.g25.c2202 b281
  have b429 : ¬ v 429 := u2x0 h.g25.c2235 b281
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b430 : v 430 := u5x3 (d9912 v h) b60 (neg2 b379) b10 b429
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b53 : v 53 := u2x1 h.g25.c2240 (neg2 b430)
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b550 : ¬ v 550 := u3x0 h.g32.c2778 (neg2 b329) b18
  have b375 : ¬ v 375 := u19x0 (d15298 v h) b550 b578 (neg2 b53) (neg2 b329) b413 (neg2 b445) (neg2 b477) (neg2 b5) b60 (neg2 b63) (neg2 b75) b547 (neg2 b379) (neg2 b378) b575 (neg2 b6) b70 b69
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  have b3 : ¬ v 3 := u4x0 h.g2.c198 (neg2 b6) (neg2 b25) (neg2 b27)
  have b49 : ¬ v 49 := u4x2 h.g5.c480 (neg2 b25) (neg2 b29) (neg2 b53)
  have b418 : v 418 := u4x2 (d9728 v h) b60 b3 b417
  exact u2x2 h.g25.c2207 (neg2 b418) b49

theorem d15300 (v : Nat → Prop) (h : Inputs v) : v 60 ∨ ¬ v 508 ∨ ¬ v 68 ∨ v 444 ∨ v 4 ∨ v 10 ∨ v 33 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : ¬ v 60 := fun z => rejected (Or.inl z)
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b81 : ¬ v 81 := u3x1 h.g7.c619 (neg2 b68) b33
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b6 : v 6 := u8x0 (d15277 v h) b444 b4 b10 b33 b18 b69 b476
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b5 : v 5 := u12x0 (d15285 v h) b60 (neg2 b508) (neg2 b68) (neg2 b6) b444 b4 b10 b33 b59 b18 b476
  have b29 : v 29 := u13x0 (d15293 v h) (neg2 b5) b60 (neg2 b508) (neg2 b75) (neg2 b68) (neg2 b6) b444 b4 b10 b59 b18 b476
  have b477 : v 477 := u13x0 (d15297 v h) (neg2 b5) b60 (neg2 b508) (neg2 b75) (neg2 b68) (neg2 b6) b444 b4 b10 b59 b18 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b445 : ¬ v 445 := u12x0 (d15299 v h) (neg2 b477) (neg2 b29) (neg2 b5) b60 (neg2 b63) (neg2 b75) (neg2 b58) (neg2 b6) b10 b18 b69
  have b329 : ¬ v 329 := u5x0 (d10344 v h) b18 b445 b443 b444
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b426 : ¬ v 426 := u2x0 h.g25.c2227 b329
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b8 : v 8 := u5x2 (d9908 v h) b60 (neg2 b378) b426 b425
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b374 : ¬ v 374 := u3x0 h.g23.c2059 (neg2 b293) b7
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b136 : ¬ v 136 := u5x3 (d10499 v h) b414 b411 (neg2 b68) (neg2 b375)
  have b137 : v 137 := u5x2 (d10395 v h) (neg2 b413) (neg2 b375) b136 b138
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u6x0 (d13048 v h) (neg2 b508) b476 b207 (neg2 b173) b206
  exact u6x6 (d10351 v h) b445 b443 b444 (neg2 b477) (neg2 b208) (neg2 b173)

theorem d15301 (v : Nat → Prop) (h : Inputs v) : ¬ v 414 ∨ ¬ v 27 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 85 ∨ v 576 ∨ v 544 ∨ ¬ v 58 ∨ v 444 ∨ v 4 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b8 : v 8 := u11x6 (d13333 v h) (neg2 b414) b475 b443 b575 (neg2 b27) b476 (neg2 b93) b576 b444 b18
  exact u13x13 (d13351 v h) (neg2 b329) b543 b443 b575 b544 b4 (neg2 b8) (neg2 b20) (neg2 b93) (neg2 b85) b576 b444 b18

theorem d15302 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 68 ∨ v 444 ∨ v 4 ∨ v 10 ∨ v 33 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b81 : ¬ v 81 := u3x1 h.g7.c619 (neg2 b68) b33
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b60 : v 60 := u10x0 (d15300 v h) (neg2 b508) (neg2 b68) b444 b4 b10 b33 b18 b69 b476
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u6x0 (d13048 v h) (neg2 b508) b476 b207 (neg2 b173) b206
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b414 : ¬ v 414 := u12x0 (d15301 v h) (neg2 b27) (neg2 b20) (neg2 b93) (neg2 b85) b576 b544 (neg2 b58) b444 b4 b18 b476
  have b413 : v 413 := u5x3 (d10426 v h) (neg2 b63) b10 b414 b411
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b445 : ¬ v 445 := u3x0 h.g26.c2310 (neg2 b281) b18
  have b546 : v 546 := u6x2 (d10140 v h) (neg2 b281) b4 b544 b543 (neg2 b85)
  have b19 : v 19 := u8x6 (d13446 v h) (neg2 b281) b576 b444 b18 b443 b575 (neg2 b93)
  have b477 : ¬ v 477 := u6x3 (d10351 v h) b445 b443 b444 (neg2 b208) (neg2 b173)
  have b353 : v 353 := u2x1 h.g31.c2735 (neg2 b546)
  exact u7x7 (d15296 v h) (neg2 b353) (neg2 b19) b445 b477 (neg2 b58) b444 b476

theorem d15303 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ ¬ v 63 ∨ ¬ v 3 ∨ ¬ v 414 ∨ ¬ v 2 ∨ v 508 ∨ ¬ v 68 ∨ ¬ v 6 ∨ v 444 ∨ v 10 ∨ v 33 ∨ v 59 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b74 : v 74 := u2x0 h.g11.c1008 (neg2 b63)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b347 : ¬ v 347 := u3x1 h.g25.c2194 (neg2 b414) b10
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b26 : v 26 := u5x0 (d10361 v h) (neg2 b329) b477 b476 b475
  have b5 : ¬ v 5 := u8x2 (d15271 v h) (neg2 b414) b477 (neg2 b3) (neg2 b2) b475 b10 b476
  have b27 : ¬ v 27 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b25)
  have b207 : ¬ v 207 := u3x0 (d9049 v h) b27 (neg2 b74)
  have b9 : v 9 := u11x1 (d15244 v h) (neg2 b509) b27 b5 (neg2 b63) b508 (neg2 b68) b444 b33 b59 b476
  have b29 : ¬ v 29 := u4x3 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b26)
  have b580 : ¬ v 580 := u3x0 h.g35.c3103 (neg2 b63) b29
  exact u9x9 (d15242 v h) (neg2 b509) b207 (neg2 b26) b580 b29 (neg2 b2) (neg2 b68) b33 b476

theorem d15304 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ ¬ v 445 ∨ v 60 ∨ v 508 ∨ ¬ v 68 ∨ ¬ v 6 ∨ v 444 ∨ v 10 ∨ v 33 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b281 : ¬ v 281 := u3x1 h.g26.c2310 (neg2 b445) b18
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b347 : ¬ v 347 := u3x1 h.g25.c2194 (neg2 b414) b10
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b3 : v 3 := u4x0 (d10605 v h) b413 b60 (neg2 b323)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b550 : ¬ v 550 := u3x0 h.g32.c2778 (neg2 b329) b18
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b429 : ¬ v 429 := u2x0 h.g25.c2235 b281
  have b430 : v 430 := u5x3 (d9912 v h) b60 (neg2 b379) b10 b429
  have b53 : v 53 := u2x1 h.g25.c2240 (neg2 b430)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b2 : v 2 := u7x0 (d15182 v h) b508 (neg2 b379) b60 b10 b33 b373
  have b81 : ¬ v 81 := u3x1 h.g7.c619 (neg2 b68) b33
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b477 : v 477 := u13x0 (d15303 v h) (neg2 b63) (neg2 b3) (neg2 b414) (neg2 b2) b508 (neg2 b68) (neg2 b6) b444 b10 b33 b59 b476
  have b29 : v 29 := u3x2 h.g28.c2438 (neg2 b477) (neg2 b299)
  have b5 : ¬ v 5 := u19x8 (d15298 v h) (neg2 b375) b550 b578 (neg2 b53) (neg2 b329) b413 (neg2 b445) (neg2 b477) b60 (neg2 b63) (neg2 b75) b547 (neg2 b379) (neg2 b378) b575 (neg2 b6) b70 b69
  exact u9x9 (d15284 v h) (neg2 b445) (neg2 b477) (neg2 b29) b5 b60 (neg2 b58) b10 b59 b18

theorem d15305 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ v 63 ∨ ¬ v 3 ∨ ¬ v 414 ∨ v 60 ∨ v 508 ∨ ¬ v 68 ∨ ¬ v 6 ∨ v 444 ∨ v 10 ∨ v 33 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b347 : ¬ v 347 := u3x1 h.g25.c2194 (neg2 b414) b10
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b2 : v 2 := u7x0 (d15182 v h) b508 (neg2 b379) b60 b10 b33 b373
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b26 : v 26 := u5x0 (d10361 v h) (neg2 b329) b477 b476 b475
  have b5 : ¬ v 5 := u8x2 (d15271 v h) (neg2 b414) b477 (neg2 b3) (neg2 b2) b475 b10 b476
  have b27 : ¬ v 27 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b25)
  have b29 : v 29 := u12x0 (d15214 v h) (neg2 b2) b60 b5 b63 b508 (neg2 b68) b444 b10 b33 b18 b476
  have b9 : v 9 := u13x1 (d15216 v h) (neg2 b509) b27 b60 b5 b63 (neg2 b68) b444 b10 b33 b59 b18 b476
  exact u4x4 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b26) (neg2 b29)

theorem d15306 (v : Nat → Prop) (h : Inputs v) : ¬ v 445 ∨ v 60 ∨ v 508 ∨ ¬ v 68 ∨ ¬ v 6 ∨ v 444 ∨ v 10 ∨ v 33 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b281 : ¬ v 281 := u3x1 h.g26.c2310 (neg2 b445) b18
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b425 : ¬ v 425 := u2x0 h.g25.c2224 b281
  have b429 : ¬ v 429 := u2x0 h.g25.c2235 b281
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b430 : v 430 := u5x3 (d9912 v h) b60 (neg2 b379) b10 b429
  have b347 : ¬ v 347 := u3x1 h.g25.c2194 (neg2 b414) b10
  have b53 : v 53 := u2x1 h.g25.c2240 (neg2 b430)
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b35 : v 35 := u3x2 h.g29.c2563 (neg2 b509) (neg2 b287)
  have b21 : v 21 := u3x2 h.g26.c2312 (neg2 b445) (neg2 b299)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b3 : v 3 := u4x0 (d10605 v h) b413 b60 (neg2 b323)
  have b63 : ¬ v 63 := u12x0 (d15304 v h) (neg2 b445) b60 b508 (neg2 b68) (neg2 b6) b444 b10 b33 b18 b69 b476
  have b477 : v 477 := u14x0 (d15305 v h) b63 (neg2 b3) (neg2 b414) b60 b508 (neg2 b68) (neg2 b6) b444 b10 b33 b59 b18 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b20 : v 20 := u3x2 h.g26.c2311 (neg2 b445) (neg2 b293)
  have b36 : v 36 := u3x2 h.g29.c2564 (neg2 b509) (neg2 b293)
  have b52 : ¬ v 52 := u4x2 h.g4.c411 (neg2 b20) (neg2 b21) (neg2 b53)
  have b8 : ¬ v 8 := u4x1 h.g2.c238 (neg2 b6) (neg2 b35) (neg2 b36)
  have b426 : ¬ v 426 := u2x0 h.g25.c2229 b52
  exact u5x5 (d9908 v h) b60 (neg2 b378) b8 b426 b425

theorem d15307 (v : Nat → Prop) (h : Inputs v) : ¬ v 341 ∨ v 509 ∨ ¬ v 45 ∨ v 426 ∨ v 445 ∨ v 60 ∨ v 508 ∨ v 443 ∨ ¬ v 378 ∨ ¬ v 6 ∨ v 444 ∨ v 507 := by
  apply Classical.byContradiction
  intro rejected
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inl z))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b426 : ¬ v 426 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b445 : ¬ v 445 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b21 : v 21 := u5x0 (d10345 v h) (neg2 b347) b445 b443 b444
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b35 : v 35 := u5x0 (d10121 v h) (neg2 b335) b509 b508 b507
  have b36 : v 36 := u5x0 (d10124 v h) (neg2 b341) b509 b508 b507
  have b20 : v 20 := u5x1 (d10346 v h) (neg2 b341) b445 b443 b444
  have b8 : ¬ v 8 := u4x1 h.g2.c238 (neg2 b6) (neg2 b35) (neg2 b36)
  have b44 : ¬ v 44 := u4x2 h.g4.c383 (neg2 b20) (neg2 b21) (neg2 b45)
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  exact u2x2 h.g25.c2226 (neg2 b425) b44

theorem d15308 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ v 44 ∨ v 277 ∨ v 582 ∨ v 5 ∨ v 36 ∨ v 28 ∨ ¬ v 477 ∨ ¬ v 275 ∨ ¬ v 21 ∨ v 546 ∨ ¬ v 281 ∨ v 445 ∨ ¬ v 68 ∨ v 444 ∨ v 4 ∨ v 10 ∨ v 33 ∨ v 138 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inl z))
  have b277 : ¬ v 277 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b582 : ¬ v 582 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b546 : ¬ v 546 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b445 : ¬ v 445 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b81 : ¬ v 81 := u3x1 h.g7.c619 (neg2 b68) b33
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b276 : ¬ v 276 := u3x0 h.g15.c1302 (neg2 b75) b33
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b85 : ¬ v 85 := u6x5 (d10140 v h) (neg2 b281) b4 b546 b544 b543
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b136 : v 136 := u4x2 (d10384 v h) (neg2 b63) b137 b138
  have b207 : ¬ v 207 := u6x0 (d15264 v h) (neg2 b477) b445 (neg2 b136) b443 b444
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b173 : ¬ v 173 := u6x5 (d10351 v h) b445 b443 b444 (neg2 b477) (neg2 b208)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b580 : v 580 := u6x5 (d10208 v h) b28 (neg2 b293) b582 b579 (neg2 b94)
  have b172 : v 172 := u3x1 (d10333 v h) b5 b173
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b29 : v 29 := u3x2 h.g35.c3103 (neg2 b580) (neg2 b63)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b96 : ¬ v 96 := u3x1 h.g12.c1048 (neg2 b208) b44
  have b17 : ¬ v 17 := u4x0 h.g3.c312 (neg2 b21) (neg2 b25) (neg2 b29)
  have b279 : v 279 := u7x5 (d10009 v h) b17 (neg2 b86) b280 b277 b276 (neg2 b275)
  exact u2x2 h.g15.c1319 (neg2 b279) b96

theorem d15309 (v : Nat → Prop) (h : Inputs v) : v 60 ∨ ¬ v 68 ∨ v 444 ∨ v 4 ∨ v 10 ∨ v 33 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : ¬ v 60 := fun z => rejected (Or.inl z)
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b508 : ¬ v 508 := u9x0 (d15302 v h) (neg2 b68) b444 b4 b10 b33 b18 b69 b476
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b6 : v 6 := u8x0 (d15277 v h) b444 b4 b10 b33 b18 b69 b476
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u7x0 (d15182 v h) b508 (neg2 b379) b60 b10 b33 b373
  have b445 : ¬ v 445 := u11x0 (d15306 v h) b60 b508 (neg2 b68) (neg2 b6) b444 b10 b33 b18 b69 b476
  have b329 : ¬ v 329 := u5x0 (d10344 v h) b18 b445 b443 b444
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b426 : ¬ v 426 := u2x0 h.g25.c2227 b329
  have b430 : ¬ v 430 := u2x0 h.g25.c2238 b329
  have b390 : ¬ v 390 := u2x0 h.g23.c2091 (neg2 b335)
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b429 : v 429 := u5x4 (d9912 v h) b60 (neg2 b379) b10 b430
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b299 : ¬ v 299 := u3x1 h.g24.c2186 (neg2 b413) b10
  have b45 : v 45 := u2x1 h.g25.c2237 (neg2 b429)
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b513 : ¬ v 513 := u2x0 h.g29.c2580 b299
  have b525 : ¬ v 525 := u2x0 h.g30.c2613 b299
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b35 : v 35 := u5x0 (d10121 v h) (neg2 b335) b509 b508 b507
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b546 : ¬ v 546 := u3x0 h.g31.c2740 (neg2 b347) b10
  have b21 : v 21 := u5x0 (d10345 v h) (neg2 b347) b445 b443 b444
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b3 : v 3 := u3x2 h.g24.c2183 (neg2 b413) (neg2 b275)
  have b341 : ¬ v 341 := u12x0 (d15307 v h) b509 (neg2 b45) b426 b445 b60 b508 b443 (neg2 b378) (neg2 b6) b444 b507
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b26 : v 26 := u3x2 h.g28.c2436 (neg2 b477) (neg2 b281)
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  have b8 : v 8 := u3x2 h.g24.c2185 (neg2 b413) (neg2 b293)
  have b7 : v 7 := u3x2 h.g23.c2059 (neg2 b374) (neg2 b293)
  have b28 : ¬ v 28 := u4x3 h.g0.c65 (neg2 b2) (neg2 b7) (neg2 b26)
  have b27 : ¬ v 27 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b25)
  have b1 : ¬ v 1 := u4x0 h.g0.c57 (neg2 b2) (neg2 b25) (neg2 b26)
  have b36 : ¬ v 36 := u4x3 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b35)
  have b5 : ¬ v 5 := u4x0 h.g0.c14 (neg2 b7) (neg2 b6) (neg2 b8)
  have b582 : ¬ v 582 := u3x0 h.g35.c3117 (neg2 b335) b27
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b389 : v 389 := u5x4 (d9716 v h) b59 (neg2 b377) b390 b5
  have b43 : v 43 := u2x1 h.g23.c2089 (neg2 b389)
  have b44 : ¬ v 44 := u4x3 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b43)
  have b63 : ¬ v 63 := u19x0 (d15308 v h) b44 b277 b582 b5 b36 b28 (neg2 b477) (neg2 b275) (neg2 b21) b546 (neg2 b281) b445 (neg2 b68) b444 b4 b10 b33 b138
  have b514 : v 514 := u4x2 (d9770 v h) b63 b513 b33
  have b526 : v 526 := u5x3 (d9984 v h) b63 (neg2 b378) b36 b525
  have b49 : v 49 := u2x1 h.g29.c2585 (neg2 b514)
  have b52 : v 52 := u2x1 h.g30.c2618 (neg2 b526)
  exact u4x4 h.g3.c283 (neg2 b3) (neg2 b8) (neg2 b49) (neg2 b52)

theorem d15310 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ v 413 ∨ ¬ v 85 ∨ v 508 ∨ v 543 ∨ v 411 ∨ v 4 ∨ v 10 ∨ v 507 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b299 : ¬ v 299 := u7x4 (d11698 v h) (neg2 b63) b543 b411 b10 b4 (neg2 b85)
  have b414 : v 414 := u5x2 (d10426 v h) (neg2 b63) b10 b413 b411
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b347 : ¬ v 347 := u3x1 h.g25.c2194 (neg2 b414) b10
  exact u4x4 (d10119 v h) b347 b509 b508 b507

theorem d15312 (v : Nat → Prop) (h : Inputs v) : ¬ v 323 ∨ v 477 ∨ ¬ v 173 ∨ ¬ v 85 ∨ v 544 ∨ v 508 ∨ v 206 ∨ v 543 ∨ v 475 ∨ ¬ v 6 ∨ v 10 ∨ v 33 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inl z))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b509 : v 509 := u4x2 (d10463 v h) (neg2 b323) b33 b508
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b208 : v 208 := u7x4 (d10375 v h) b477 b476 b475 (neg2 b509) b207 b206
  have b546 : v 546 := u6x2 (d10139 v h) b10 (neg2 b299) b544 b543 (neg2 b85)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b3 : v 3 := u3x2 h.g31.c2736 (neg2 b546) (neg2 b323)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  exact u4x4 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b25) (neg2 b27)

theorem d15313 (v : Nat → Prop) (h : Inputs v) : ¬ v 445 ∨ v 529 ∨ ¬ v 3 ∨ ¬ v 305 ∨ ¬ v 36 ∨ ¬ v 275 ∨ ¬ v 93 ∨ ¬ v 85 ∨ v 576 ∨ v 508 ∨ v 543 ∨ v 475 ∨ v 411 ∨ ¬ v 378 ∨ ¬ v 380 ∨ ¬ v 6 ∨ v 444 ∨ v 4 ∨ v 10 ∨ v 33 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b529 : ¬ v 529 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b305 : v 305 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b380 : v 380 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b513 : ¬ v 513 := u2x0 h.g29.c2581 (neg2 b275)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b281 : ¬ v 281 := u3x1 h.g26.c2310 (neg2 b445) b18
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b63 : ¬ v 63 := u9x0 (d15310 v h) b413 (neg2 b85) b508 b543 b411 b4 b10 b507
  have b17 : v 17 := u3x2 h.g26.c2309 (neg2 b445) (neg2 b275)
  have b514 : v 514 := u4x2 (d9770 v h) b63 b513 b33
  have b49 : v 49 := u2x1 h.g29.c2585 (neg2 b514)
  have b22 : v 22 := u3x2 h.g26.c2313 (neg2 b445) (neg2 b305)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b54 : ¬ v 54 := u4x3 h.g4.c397 (neg2 b17) (neg2 b22) (neg2 b49)
  have b20 : v 20 := u8x7 (d6887 v h) (neg2 b378) (neg2 b93) b475 b444 b576 b476 b19
  have b530 : ¬ v 530 := u2x0 h.g30.c2629 b54
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  exact u5x5 (d9988 v h) b63 (neg2 b380) b38 b529 b530

theorem d15314 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ ¬ v 173 ∨ ¬ v 85 ∨ v 544 ∨ v 576 ∨ ¬ v 73 ∨ v 508 ∨ v 206 ∨ ¬ v 58 ∨ ¬ v 6 ∨ v 444 ∨ v 4 ∨ v 10 ∨ v 33 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b323 : ¬ v 323 := u13x0 (d15312 v h) b477 (neg2 b173) (neg2 b85) b544 b508 b206 b543 b475 (neg2 b6) b10 b33 b476
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b513 : ¬ v 513 := u2x0 h.g29.c2581 (neg2 b275)
  have b509 : ¬ v 509 := u3x0 h.g29.c2561 (neg2 b275) b33
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b36 : v 36 := u5x0 (d10124 v h) (neg2 b341) b509 b508 b507
  have b546 : ¬ v 546 := u3x0 h.g31.c2740 (neg2 b347) b10
  have b29 : v 29 := u5x1 (d10362 v h) (neg2 b347) b477 b476 b475
  have b299 : ¬ v 299 := u6x1 (d10139 v h) b10 b546 b544 b543 (neg2 b85)
  have b305 : v 305 := u5x0 (d10135 v h) b546 b544 b543 (neg2 b85)
  have b3 : v 3 := u5x0 (d10476 v h) (neg2 b275) b546 b544 (neg2 b85)
  have b529 : ¬ v 529 := u2x0 h.g30.c2624 b299
  have b445 : ¬ v 445 := u22x0 (d15313 v h) b529 (neg2 b3) (neg2 b305) (neg2 b36) (neg2 b275) (neg2 b93) (neg2 b85) b576 b508 b543 b475 b411 (neg2 b378) (neg2 b380) (neg2 b6) b444 b4 b10 b33 b18 b476
  have b414 : ¬ v 414 := u3x0 h.g25.c2194 (neg2 b347) b10
  have b21 : v 21 := u5x0 (d10345 v h) (neg2 b347) b445 b443 b444
  have b281 : ¬ v 281 := u6x0 (d10140 v h) b4 b546 b544 b543 (neg2 b85)
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b20 : v 20 := u5x1 (d10346 v h) (neg2 b341) b445 b443 b444
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b425 : ¬ v 425 := u2x0 h.g25.c2224 b281
  have b27 : v 27 := u5x1 (d10366 v h) (neg2 b335) b477 b476 b475
  have b35 : v 35 := u5x0 (d10121 v h) (neg2 b335) b509 b508 b507
  have b63 : ¬ v 63 := u9x0 (d15310 v h) b413 (neg2 b85) b508 b543 b411 b4 b10 b507
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  have b8 : ¬ v 8 := u4x1 h.g2.c238 (neg2 b6) (neg2 b35) (neg2 b36)
  have b514 : v 514 := u4x2 (d9770 v h) b63 b513 b33
  have b17 : v 17 := u6x3 (d12004 v h) (neg2 b275) b576 b444 b19 (neg2 b93)
  have b578 : ¬ v 578 := u3x0 h.g35.c3076 (neg2 b335) b19
  have b62 : ¬ v 62 := u5x0 (d9909 v h) (neg2 b378) b8 b426 b425
  have b49 : v 49 := u2x1 h.g29.c2585 (neg2 b514)
  have b22 : v 22 := u6x0 (d10202 v h) (neg2 b305) b576 b578 b575 (neg2 b93)
  have b38 : ¬ v 38 := u15x1 (d13007 v h) (neg2 b36) b544 b414 b413 b508 b62 (neg2 b20) b509 (neg2 b17) b148 (neg2 b3) (neg2 b85) b18 (neg2 b73)
  have b54 : ¬ v 54 := u4x3 h.g4.c397 (neg2 b17) (neg2 b22) (neg2 b49)
  have b530 : v 530 := u5x4 (d9988 v h) b63 (neg2 b380) b38 b529
  exact u2x2 h.g30.c2629 (neg2 b530) b54

theorem d15315 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 578 ∨ ¬ v 20 ∨ ¬ v 287 ∨ ¬ v 293 ∨ ¬ v 85 ∨ v 544 ∨ v 508 ∨ ¬ v 58 ∨ v 444 ∨ v 10 ∨ v 33 ∨ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b578 : v 578 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b389 : ¬ v 389 := u2x0 h.g23.c2088 (neg2 b287)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b374 : ¬ v 374 := u3x0 h.g23.c2058 (neg2 b287) b5
  have b390 : v 390 := u5x2 (d9716 v h) b59 (neg2 b377) b5 b389
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b51 : v 51 := u2x1 h.g23.c2092 (neg2 b390)
  have b323 : v 323 := u2x1 h.g23.c2090 (neg2 b390)
  have b35 : v 35 := u7x1 (d15166 v h) (neg2 b375) b5 b443 b508 b444 b33
  have b509 : v 509 := u4x2 (d10463 v h) (neg2 b323) b33 b508
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b36 : v 36 := u3x2 h.g29.c2564 (neg2 b509) (neg2 b293)
  have b546 : v 546 := u6x2 (d10139 v h) b10 (neg2 b299) b544 b543 (neg2 b85)
  have b52 : ¬ v 52 := u4x3 h.g6.c546 (neg2 b35) (neg2 b36) (neg2 b51)
  have b353 : v 353 := u2x1 h.g31.c2735 (neg2 b546)
  have b394 : ¬ v 394 := u2x0 h.g23.c2103 b52
  have b11 : v 11 := u3x2 h.g23.c2069 (neg2 b375) (neg2 b353)
  have b22 : v 22 := u3x2 h.g35.c3079 (neg2 b578) (neg2 b353)
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  exact u4x4 h.g0.c48 (neg2 b7) (neg2 b11) (neg2 b20) (neg2 b22)

theorem d15316 (v : Nat → Prop) (h : Inputs v) : ¬ v 375 ∨ ¬ v 5 ∨ ¬ v 359 ∨ ¬ v 85 ∨ v 544 ∨ v 508 ∨ v 543 ∨ ¬ v 6 ∨ v 10 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b359 : v 359 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b13 : v 13 := u3x2 h.g23.c2070 (neg2 b375) (neg2 b359)
  have b509 : v 509 := u4x2 (d10463 v h) (neg2 b323) b33 b508
  have b14 : ¬ v 14 := u4x3 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b546 : ¬ v 546 := u3x0 h.g31.c2741 (neg2 b359) b14
  exact u6x6 (d10139 v h) b10 (neg2 b299) b546 b544 b543 (neg2 b85)

theorem d15317 (v : Nat → Prop) (h : Inputs v) : ¬ v 445 ∨ ¬ v 477 ∨ ¬ v 93 ∨ ¬ v 85 ∨ v 544 ∨ v 576 ∨ v 508 ∨ ¬ v 58 ∨ ¬ v 6 ∨ v 444 ∨ v 4 ∨ v 10 ∨ v 33 ∨ v 59 ∨ v 138 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b20 : v 20 := u3x2 h.g26.c2311 (neg2 b445) (neg2 b293)
  have b27 : v 27 := u3x2 h.g28.c2437 (neg2 b477) (neg2 b287)
  have b578 : v 578 := u7x0 (d13191 v h) (neg2 b445) (neg2 b477) (neg2 b27) b575 (neg2 b93) b576
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b17 : v 17 := u4x0 (d11251 v h) (neg2 b445) (neg2 b578) (neg2 b58)
  have b5 : v 5 := u13x0 (d15315 v h) (neg2 b578) (neg2 b20) (neg2 b287) (neg2 b293) (neg2 b85) b544 b508 (neg2 b58) b444 b10 b33 b59
  have b29 : v 29 := u11x1 (d15230 v h) (neg2 b27) (neg2 b5) b508 (neg2 b58) b4 b10 b33 b373 b138 b476
  have b375 : ¬ v 375 := u10x0 (d15316 v h) (neg2 b5) (neg2 b359) (neg2 b85) b544 b508 b543 (neg2 b6) b10 b33
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b7 : v 7 := u3x2 h.g23.c2059 (neg2 b374) (neg2 b293)
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  have b19 : ¬ v 19 := u4x2 h.g0.c42 (neg2 b5) (neg2 b7) (neg2 b20)
  have b21 : ¬ v 21 := u4x1 h.g3.c312 (neg2 b17) (neg2 b25) (neg2 b29)
  exact u9x9 (d13753 v h) b575 b21 b508 b576 b19 b443 b444 b507 (neg2 b93)

theorem d15318 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 29 ∨ ¬ v 36 ∨ ¬ v 335 ∨ ¬ v 477 ∨ ¬ v 93 ∨ v 576 ∨ v 508 ∨ ¬ v 58 ∨ v 444 ∨ v 33 ∨ v 59 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b335 : v 335 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b390 : ¬ v 390 := u2x0 h.g23.c2091 (neg2 b335)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b389 : v 389 := u5x4 (d9716 v h) b59 (neg2 b377) b390 b5
  have b375 : ¬ v 375 := u3x0 h.g23.c2066 (neg2 b335) b5
  have b275 : v 275 := u2x1 h.g23.c2087 (neg2 b389)
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b509 : ¬ v 509 := u3x0 h.g29.c2561 (neg2 b275) b33
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  have b21 : v 21 := u7x2 (d15167 v h) (neg2 b374) b5 b443 b508 b444 b33
  have b20 : v 20 := u11x9 (d12765 v h) b576 b444 (neg2 b293) b508 b476 (neg2 b378) b509 b475 b507 (neg2 b93)
  have b35 : v 35 := u5x0 (d10121 v h) (neg2 b335) b509 b508 b507
  have b17 : ¬ v 17 := u4x0 h.g3.c312 (neg2 b21) (neg2 b25) (neg2 b29)
  have b19 : ¬ v 19 := u4x0 h.g4.c350 (neg2 b20) (neg2 b35) (neg2 b36)
  exact u6x6 (d12004 v h) (neg2 b275) b576 b444 b17 b19 (neg2 b93)

theorem d15319 (v : Nat → Prop) (h : Inputs v) : ¬ v 375 ∨ v 78 ∨ ¬ v 5 ∨ ¬ v 29 ∨ ¬ v 102 ∨ v 99 ∨ ¬ v 477 ∨ ¬ v 93 ∨ v 544 ∨ v 572 ∨ ¬ v 60 ∨ v 508 ∨ v 571 ∨ v 543 ∨ v 575 ∨ ¬ v 6 ∨ v 10 ∨ v 33 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b99 : ¬ v 99 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b572 : ¬ v 572 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b571 : ¬ v 571 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b359 : ¬ v 359 := u10x2 (d15316 v h) (neg2 b375) (neg2 b5) (neg2 b85) b544 b508 b543 (neg2 b6) b10 b33
  have b509 : v 509 := u4x2 (d10463 v h) (neg2 b323) b33 b508
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  have b574 : ¬ v 574 := u2x0 h.g34.c3032 b359
  have b578 : ¬ v 578 := u2x0 h.g35.c3073 b359
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b612 : v 612 := u5x1 (d12729 v h) b614 (neg2 b477) (neg2 b509) (neg2 b102)
  have b92 : ¬ v 92 := u6x5 (d10195 v h) b10 (neg2 b299) b574 b572 b571
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b21 : v 21 := u6x0 (d10206 v h) (neg2 b299) b576 b578 b575 (neg2 b93)
  have b34 : v 34 := u3x2 h.g39.c3438 (neg2 b612) (neg2 b60)
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b31 : v 31 := u3x2 h.g28.c2440 (neg2 b477) (neg2 b311)
  have b39 : v 39 := u3x2 h.g29.c2566 (neg2 b509) (neg2 b311)
  have b26 : v 26 := u10x3 (d13384 v h) b99 b78 b18 (neg2 b21) b148 (neg2 b29) b153 (neg2 b74) (neg2 b73)
  exact u4x4 h.g5.c432 (neg2 b26) (neg2 b31) (neg2 b34) (neg2 b39)

theorem d15320 (v : Nat → Prop) (h : Inputs v) : ¬ v 374 ∨ ¬ v 5 ∨ ¬ v 36 ∨ ¬ v 335 ∨ ¬ v 293 ∨ v 508 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b335 : v 335 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b7 : v 7 := u3x2 h.g23.c2059 (neg2 b374) (neg2 b293)
  have b509 : ¬ v 509 := u3x0 h.g29.c2561 (neg2 b275) b33
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  exact u5x5 (d10121 v h) b35 (neg2 b335) b509 b508 b507

theorem d15321 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ v 444 ∨ v 4 ∨ v 10 ∨ v 33 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b6 : v 6 := u8x0 (d15277 v h) b444 b4 b10 b33 b18 b69 b476
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b81 : ¬ v 81 := u3x1 h.g7.c619 (neg2 b68) b33
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b571 : ¬ v 571 := u2x0 h.g34.c3001 (neg2 b58)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b508 : ¬ v 508 := u9x0 (d15302 v h) (neg2 b68) b444 b4 b10 b33 b18 b69 b476
  have b60 : v 60 := u9x0 (d15309 v h) (neg2 b68) b444 b4 b10 b33 b18 b69 b476
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b572 : ¬ v 572 := u3x0 h.g34.c3018 (neg2 b60) b4
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b477 : v 477 := u16x0 (d15314 v h) (neg2 b173) (neg2 b85) b544 b576 (neg2 b73) b508 b206 (neg2 b58) (neg2 b6) b444 b4 b10 b33 b18 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b445 : ¬ v 445 := u16x0 (d15317 v h) (neg2 b477) (neg2 b93) (neg2 b85) b544 b576 b508 (neg2 b58) (neg2 b6) b444 b4 b10 b33 b59 b138 b476
  have b329 : ¬ v 329 := u5x0 (d10344 v h) b18 b445 b443 b444
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b208 : ¬ v 208 := u6x4 (d10351 v h) b445 b443 b444 (neg2 b477) (neg2 b173)
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b5 : v 5 := u13x0 (d15318 v h) (neg2 b29) (neg2 b36) (neg2 b335) (neg2 b477) (neg2 b93) b576 b508 (neg2 b58) b444 b33 b59 b476
  have b374 : ¬ v 374 := u7x0 (d15320 v h) (neg2 b5) (neg2 b36) (neg2 b335) (neg2 b293) b508 b33
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b359 : ¬ v 359 := u10x2 (d15316 v h) (neg2 b375) (neg2 b5) (neg2 b85) b544 b508 b543 (neg2 b6) b10 b33
  have b78 : v 78 := u19x1 (d15319 v h) (neg2 b375) (neg2 b5) (neg2 b29) (neg2 b102) b99 (neg2 b477) (neg2 b93) b544 b572 (neg2 b60) b508 b571 b543 b575 (neg2 b6) b10 b33 b18
  have b578 : ¬ v 578 := u2x0 h.g35.c3073 b359
  have b413 : v 413 := u3x2 (d8262 v h) (neg2 b78) b414
  have b281 : ¬ v 281 := u6x0 (d10200 v h) b18 b576 b578 b575 (neg2 b93)
  exact u2x2 h.g24.c2182 (neg2 b413) b281

theorem d15322 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ ¬ v 323 ∨ ¬ v 41 ∨ ¬ v 42 ∨ ¬ v 329 ∨ v 475 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b26 : v 26 := u5x0 (d10361 v h) (neg2 b329) b477 b476 b475
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  exact u4x4 h.g5.c449 (neg2 b25) (neg2 b26) (neg2 b41) (neg2 b42)

theorem d15323 (v : Nat → Prop) (h : Inputs v) : ¬ v 445 ∨ ¬ v 378 ∨ v 63 ∨ v 61 ∨ v 60 ∨ v 75 ∨ ¬ v 6 ∨ v 10 ∨ v 33 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b81 : v 81 := u2x1 h.g13.c1141 b75
  have b475 : ¬ v 475 := u2x0 h.g27.c2415 (neg2 b81)
  have b411 : ¬ v 411 := u2x0 h.g24.c2163 (neg2 b81)
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b281 : ¬ v 281 := u3x1 h.g26.c2310 (neg2 b445) b18
  have b521 : ¬ v 521 := u2x0 h.g30.c2603 (neg2 b287)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b425 : ¬ v 425 := u2x0 h.g25.c2224 b281
  have b429 : ¬ v 429 := u2x0 h.g25.c2235 b281
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b430 : v 430 := u5x3 (d9912 v h) b60 (neg2 b379) b10 b429
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b347 : ¬ v 347 := u3x1 h.g25.c2194 (neg2 b414) b10
  have b53 : v 53 := u2x1 h.g25.c2240 (neg2 b430)
  have b454 : ¬ v 454 := u2x0 h.g26.c2343 (neg2 b329)
  have b514 : ¬ v 514 := u2x0 h.g29.c2583 b347
  have b522 : ¬ v 522 := u2x0 h.g30.c2605 b347
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b453 : v 453 := u5x2 (d9928 v h) b61 (neg2 b376) b18 b454
  have b513 : v 513 := u4x1 (d9770 v h) b63 b514 b33
  have b35 : v 35 := u5x2 (d9980 v h) b63 (neg2 b377) b522 b521
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b42 : v 42 := u2x1 h.g26.c2341 (neg2 b453)
  have b41 : v 41 := u2x1 h.g29.c2582 (neg2 b513)
  have b21 : v 21 := u3x2 h.g26.c2312 (neg2 b445) (neg2 b299)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : v 375 := u3x2 (d8150 v h) b75 b374
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b477 : v 477 := u7x0 (d15322 v h) (neg2 b323) (neg2 b41) (neg2 b42) (neg2 b329) b475 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b20 : v 20 := u3x2 h.g26.c2311 (neg2 b445) (neg2 b293)
  have b36 : v 36 := u3x2 h.g29.c2564 (neg2 b509) (neg2 b293)
  have b52 : ¬ v 52 := u4x2 h.g4.c411 (neg2 b20) (neg2 b21) (neg2 b53)
  have b8 : ¬ v 8 := u4x1 h.g2.c238 (neg2 b6) (neg2 b35) (neg2 b36)
  have b426 : ¬ v 426 := u2x0 h.g25.c2229 b52
  exact u5x5 (d9908 v h) b60 (neg2 b378) b8 b426 b425

theorem d15324 (v : Nat → Prop) (h : Inputs v) : v 444 ∨ v 4 ∨ v 10 ∨ v 33 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : ¬ v 444 := fun z => rejected (Or.inl z)
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b6 : v 6 := u8x0 (d15277 v h) b444 b4 b10 b33 b18 b69 b476
  have b68 : ¬ v 68 := u8x0 (d15321 v h) b444 b4 b10 b33 b18 b69 b476
  have b75 : ¬ v 75 := u5x1 (d10407 v h) b33 b68 b69 b70
  have b60 : ¬ v 60 := u4x0 (d10398 v h) b68 b69 b70
  have b61 : ¬ v 61 := u4x0 (d10402 v h) b68 b69 b70
  have b62 : ¬ v 62 := u4x0 (d10396 v h) b68 b69 b70
  have b63 : ¬ v 63 := u4x0 (d10549 v h) b68 b69 b70
  have b81 : v 81 := u2x1 h.g13.c1141 b75
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b411 : ¬ v 411 := u2x0 h.g24.c2163 (neg2 b81)
  have b475 : ¬ v 475 := u2x0 h.g27.c2415 (neg2 b81)
  have b443 : ¬ v 443 := u2x0 h.g26.c2289 (neg2 b81)
  have b445 : ¬ v 445 := u11x0 (d15323 v h) (neg2 b378) b63 b61 b60 b75 (neg2 b6) b10 b33 b18 b476
  have b329 : ¬ v 329 := u5x0 (d10344 v h) b18 b445 b443 b444
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b426 : ¬ v 426 := u2x0 h.g25.c2227 b329
  have b430 : ¬ v 430 := u2x0 h.g25.c2238 b329
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b429 : v 429 := u5x4 (d9912 v h) b60 (neg2 b379) b10 b430
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b299 : ¬ v 299 := u3x1 h.g24.c2186 (neg2 b413) b10
  have b45 : v 45 := u2x1 h.g25.c2237 (neg2 b429)
  have b453 : ¬ v 453 := u2x0 h.g26.c2340 (neg2 b281)
  have b485 : ¬ v 485 := u2x0 h.g28.c2466 (neg2 b281)
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b513 : ¬ v 513 := u2x0 h.g29.c2580 b299
  have b454 : v 454 := u5x4 (d9928 v h) b61 (neg2 b376) b453 b18
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b341 : ¬ v 341 := u12x0 (d15307 v h) b509 (neg2 b45) b426 b445 b60 b508 b443 (neg2 b378) (neg2 b6) b444 b507
  have b514 : v 514 := u4x2 (d9770 v h) b63 b513 b33
  have b50 : v 50 := u2x1 h.g26.c2344 (neg2 b454)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b486 : ¬ v 486 := u2x0 h.g28.c2468 b341
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  have b49 : v 49 := u2x1 h.g29.c2585 (neg2 b514)
  have b374 : v 374 := u3x1 (d8150 v h) b75 b375
  have b26 : v 26 := u5x3 (d9952 v h) b62 (neg2 b376) b485 b486
  have b25 : ¬ v 25 := u4x0 h.g5.c477 (neg2 b26) (neg2 b49) (neg2 b50)
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  exact u3x3 h.g28.c2435 (neg2 b477) (neg2 b275) b25

theorem d15325 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 550 ∨ v 578 ∨ ¬ v 287 ∨ v 547 ∨ v 575 ∨ ¬ v 61 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inl z))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b548 : ¬ v 548 := u3x0 h.g32.c2763 (neg2 b61) b19
  exact u9x9 (d10629 v h) (neg2 b287) b576 b575 b550 b578 b19 (neg2 b75) b548 b547

theorem d15327 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ v 29 ∨ v 331 ∨ ¬ v 172 ∨ v 548 ∨ ¬ v 53 ∨ ¬ v 51 ∨ v 582 ∨ v 586 ∨ ¬ v 26 ∨ ¬ v 329 ∨ ¬ v 21 ∨ ¬ v 35 ∨ ¬ v 508 ∨ v 591 ∨ v 579 ∨ v 547 ∨ v 206 ∨ v 242 ∨ v 241 ∨ v 330 ∨ v 583 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b582 : ¬ v 582 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b586 : ¬ v 586 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b591 : ¬ v 591 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b330 : ¬ v 330 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b580 : ¬ v 580 := u3x0 h.g35.c3103 (neg2 b63) b29
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b37 : ¬ v 37 := u4x1 h.g6.c547 (neg2 b35) (neg2 b51) (neg2 b53)
  have b584 : ¬ v 584 := u3x0 h.g36.c3144 (neg2 b63) b37
  have b550 : ¬ v 550 := u3x0 h.g32.c2778 (neg2 b329) b18
  have b39 : ¬ v 39 := u4x1 h.g6.c549 (neg2 b35) (neg2 b51) (neg2 b55)
  have b23 : ¬ v 23 := u4x1 h.g5.c416 (neg2 b21) (neg2 b53) (neg2 b55)
  have b65 : ¬ v 65 := u3x1 h.g29.c2558 (neg2 b508) b39
  have b311 : ¬ v 311 := u6x1 (d10144 v h) b23 (neg2 b86) b548 b547 b550
  have b592 : ¬ v 592 := u2x0 h.g36.c3221 b65
  have b94 : ¬ v 94 := u5x3 (d10207 v h) b311 b582 b579 b580
  have b95 : ¬ v 95 := u5x2 (d10215 v h) b311 b586 b584 b583
  have b97 : ¬ v 97 := u4x1 (d10231 v h) b311 b592 b591
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b333 : ¬ v 333 := u2x0 h.g19.c1736 b97
  have b27 : v 27 := u6x2 (d10536 v h) b208 b29 (neg2 b172) b206 b242
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b334 : v 334 := u7x2 (d10074 v h) (neg2 b86) b18 b331 (neg2 b329) b333 b330
  have b34 : ¬ v 34 := u4x2 h.g5.c428 (neg2 b26) (neg2 b27) (neg2 b35)
  exact u3x3 h.g19.c1748 (neg2 b334) (neg2 b102) b34

theorem d15328 (v : Nat → Prop) (h : Inputs v) : ¬ v 405 ∨ v 612 ∨ v 584 ∨ ¬ v 323 ∨ ¬ v 75 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b405 : v 405 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inl z))
  have b584 : ¬ v 584 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  have b586 : ¬ v 586 := u3x0 h.g36.c3156 (neg2 b323) b33
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b583 : ¬ v 583 := u2x0 (d8439 v h) b33
  have b311 : ¬ v 311 := u2x1 h.g24.c2132 (neg2 b405)
  have b275 : v 275 := u2x1 h.g24.c2131 (neg2 b405)
  have b95 : ¬ v 95 := u5x2 (d10215 v h) b311 b586 b584 b583
  have b102 : ¬ v 102 := u5x4 (d10274 v h) (neg2 b275) b33 b614 b612
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  exact u4x4 (d10000 v h) b102 b243 b242 b241

theorem d15329 (v : Nat → Prop) (h : Inputs v) : v 173 ∨ ¬ v 55 ∨ v 548 ∨ ¬ v 53 ∨ ¬ v 51 ∨ v 582 ∨ v 586 ∨ ¬ v 26 ∨ ¬ v 329 ∨ v 6 ∨ ¬ v 21 ∨ ¬ v 35 ∨ ¬ v 508 ∨ v 591 ∨ v 579 ∨ v 475 ∨ v 547 ∨ v 206 ∨ v 242 ∨ v 241 ∨ v 330 ∨ ¬ v 74 ∨ v 4 ∨ v 583 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : ¬ v 173 := fun z => rejected (Or.inl z)
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b582 : ¬ v 582 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b586 : ¬ v 586 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b591 : ¬ v 591 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b330 : ¬ v 330 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))))
  have b39 : ¬ v 39 := u4x1 h.g6.c549 (neg2 b35) (neg2 b51) (neg2 b55)
  have b65 : ¬ v 65 := u3x1 h.g29.c2558 (neg2 b508) b39
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b23 : ¬ v 23 := u4x1 h.g5.c416 (neg2 b21) (neg2 b53) (neg2 b55)
  have b550 : ¬ v 550 := u3x0 h.g32.c2778 (neg2 b329) b18
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : ¬ v 137 := u3x2 (d9424 v h) b6 b173
  have b172 : v 172 := u3x1 (d10332 v h) b6 b173
  have b136 : v 136 := u4x2 (d10384 v h) (neg2 b63) b137 b138
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b29 : v 29 := u23x1 (d15327 v h) (neg2 b55) b331 (neg2 b172) b548 (neg2 b53) (neg2 b51) b582 b586 (neg2 b26) (neg2 b329) (neg2 b21) (neg2 b35) (neg2 b508) b591 b579 b547 b206 b242 b241 b330 b583 b18
  have b311 : ¬ v 311 := u6x1 (d10144 v h) b23 (neg2 b86) b548 b547 b550
  have b27 : ¬ v 27 := u4x0 h.g5.c491 (neg2 b29) (neg2 b51) (neg2 b53)
  have b94 : ¬ v 94 := u5x3 (d10207 v h) b311 b582 b579 b580
  have b207 : ¬ v 207 := u3x0 (d9049 v h) b27 (neg2 b74)
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  exact u6x6 (d10511 v h) b476 b475 (neg2 b508) b208 b207 b206

theorem d15330 (v : Nat → Prop) (h : Inputs v) : v 281 ∨ v 582 ∨ ¬ v 7 ∨ ¬ v 323 ∨ ¬ v 26 ∨ ¬ v 8 ∨ ¬ v 329 ∨ v 6 ∨ ¬ v 21 ∨ ¬ v 508 ∨ v 591 ∨ v 579 ∨ ¬ v 379 ∨ v 475 ∨ ¬ v 377 ∨ ¬ v 381 ∨ v 60 ∨ ¬ v 61 ∨ v 4 ∨ v 10 ∨ v 33 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b281 : ¬ v 281 := fun z => rejected (Or.inl z)
  have b582 : ¬ v 582 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b591 : ¬ v 591 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b381 : v 381 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  have b586 : ¬ v 586 := u3x0 h.g36.c3156 (neg2 b323) b33
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b35 : v 35 := u3x2 h.g29.c2555 (neg2 b508) (neg2 b61)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b547 : ¬ v 547 := u3x0 h.g31.c2753 (neg2 b376) b18
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b330 : ¬ v 330 := u2x0 h.g19.c1709 (neg2 b61)
  have b74 : v 74 := u2x0 h.g11.c1006 (neg2 b61)
  have b583 : ¬ v 583 := u2x0 (d8439 v h) b33
  have b421 : ¬ v 421 := u2x0 h.g25.c2213 b281
  have b429 : ¬ v 429 := u2x0 h.g25.c2235 b281
  have b437 : ¬ v 437 := u2x0 h.g25.c2257 b281
  have b422 : v 422 := u5x3 (d9905 v h) (neg2 b61) (neg2 b377) b6 b421
  have b430 : v 430 := u5x3 (d9912 v h) b60 (neg2 b379) b10 b429
  have b51 : v 51 := u2x1 h.g25.c2218 (neg2 b422)
  have b53 : v 53 := u2x1 h.g25.c2240 (neg2 b430)
  have b37 : ¬ v 37 := u4x1 h.g6.c547 (neg2 b35) (neg2 b51) (neg2 b53)
  have b19 : ¬ v 19 := u4x0 h.g4.c407 (neg2 b21) (neg2 b51) (neg2 b53)
  have b584 : ¬ v 584 := u3x0 h.g36.c3144 (neg2 b63) b37
  have b612 : ¬ v 612 := u3x0 h.g39.c3441 (neg2 b63) b37
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b548 : ¬ v 548 := u3x0 h.g32.c2763 (neg2 b61) b19
  have b405 : ¬ v 405 := u6x0 (d15328 v h) b612 b584 (neg2 b323) (neg2 b75) b33
  have b55 : v 55 := u8x0 (d15250 v h) b405 (neg2 b8) (neg2 b7) b437 b60 (neg2 b381) b59
  have b39 : ¬ v 39 := u4x1 h.g6.c549 (neg2 b35) (neg2 b51) (neg2 b55)
  have b173 : v 173 := u26x0 (d15329 v h) (neg2 b55) b548 (neg2 b53) (neg2 b51) b582 b586 (neg2 b26) (neg2 b329) b6 (neg2 b21) (neg2 b35) (neg2 b508) b591 b579 b475 b547 b206 b242 b241 b330 (neg2 b74) b4 b583 b18 b476
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u5x0 (d8977 v h) (neg2 b53) (neg2 b51) (neg2 b173) (neg2 b61)
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  exact u5x5 (d10277 v h) b39 (neg2 b311) b614 b612 (neg2 b102)

theorem d15331 (v : Nat → Prop) (h : Inputs v) : ¬ v 548 ∨ ¬ v 508 ∨ ¬ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b548 : v 548 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b35 : v 35 := u3x2 h.g29.c2555 (neg2 b508) (neg2 b61)
  have b64 : v 64 := u2x1 h.g32.c2759 (neg2 b548)
  have b19 : v 19 := u3x2 h.g32.c2763 (neg2 b548) (neg2 b61)
  exact u5x5 (d11332 v h) (neg2 b64) (neg2 b35) (neg2 b508) (neg2 b444) (neg2 b19)

theorem d15332 (v : Nat → Prop) (h : Inputs v) : ¬ v 375 ∨ ¬ v 414 ∨ v 6 ∨ v 477 ∨ v 548 ∨ ¬ v 21 ∨ ¬ v 508 ∨ v 591 ∨ v 579 ∨ ¬ v 379 ∨ v 475 ∨ ¬ v 377 ∨ ¬ v 381 ∨ v 60 ∨ v 79 ∨ ¬ v 61 ∨ v 4 ∨ v 10 ∨ v 33 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b591 : ¬ v 591 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b381 : v 381 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b26 : v 26 := u5x0 (d10361 v h) (neg2 b329) b477 b476 b475
  have b550 : ¬ v 550 := u3x0 h.g32.c2778 (neg2 b329) b18
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b606 : ¬ v 606 := u3x0 h.g38.c3372 (neg2 b329) b18
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b8 : v 8 := u3x2 h.g25.c2193 (neg2 b414) (neg2 b341)
  have b35 : v 35 := u3x2 h.g29.c2555 (neg2 b508) (neg2 b61)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b603 : ¬ v 603 := u3x0 h.g38.c3347 (neg2 b376) b18
  have b547 : ¬ v 547 := u3x0 h.g31.c2753 (neg2 b376) b18
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b72 : v 72 := u2x0 h.g8.c730 (neg2 b61)
  have b57 : v 57 := u2x0 h.g7.c592 (neg2 b61)
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b7 : v 7 := u3x2 h.g23.c2067 (neg2 b375) (neg2 b341)
  have b359 : ¬ v 359 := u5x0 (d15254 v h) (neg2 b8) (neg2 b7) (neg2 b414) (neg2 b375)
  have b2 : v 2 := u3x2 h.g23.c2065 (neg2 b375) (neg2 b329)
  have b3 : v 3 := u3x2 h.g25.c2191 (neg2 b414) (neg2 b323)
  have b582 : ¬ v 582 := u2x0 h.g35.c3114 b359
  have b5 : ¬ v 5 := u8x2 (d15271 v h) (neg2 b414) b477 (neg2 b3) (neg2 b2) b475 b10 b476
  have b281 : v 281 := u24x0 (d15330 v h) b582 (neg2 b7) (neg2 b323) (neg2 b26) (neg2 b8) (neg2 b329) b6 (neg2 b21) (neg2 b508) b591 b579 (neg2 b379) b475 (neg2 b377) (neg2 b381) b60 (neg2 b61) b4 b10 b33 b59 b18 b476
  have b86 : ¬ v 86 := u6x2 (d10147 v h) (neg2 b281) b18 b548 b547 b550
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b100 : v 100 := u10x6 (d14777 v h) b79 (neg2 b57) (neg2 b72) b5 (neg2 b7) (neg2 b8) b182 b6 b177
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b604 : v 604 := u6x3 (d10260 v h) (neg2 b281) b18 (neg2 b100) b603 b606
  have b576 : v 576 := u6x2 (d10200 v h) (neg2 b281) b18 b578 b575 (neg2 b93)
  have b66 : v 66 := u2x1 h.g38.c3353 (neg2 b604)
  have b19 : v 19 := u3x2 h.g38.c3357 (neg2 b604) (neg2 b61)
  have b24 : v 24 := u3x2 h.g35.c3064 (neg2 b576) (neg2 b66)
  have b40 : v 40 := u3x2 h.g29.c2559 (neg2 b508) (neg2 b66)
  exact u4x4 h.g4.c354 (neg2 b19) (neg2 b24) (neg2 b35) (neg2 b40)

theorem d15333 (v : Nat → Prop) (h : Inputs v) : v 281 ∨ ¬ v 374 ∨ v 550 ∨ v 578 ∨ ¬ v 414 ∨ v 6 ∨ v 477 ∨ ¬ v 508 ∨ v 60 ∨ ¬ v 444 ∨ v 10 ∨ v 33 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b281 : ¬ v 281 := fun z => rejected (Or.inl z)
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b481 : ¬ v 481 := u2x0 h.g28.c2455 (neg2 b275)
  have b417 : ¬ v 417 := u2x0 h.g25.c2203 (neg2 b275)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b68 : v 68 := u4x1 (d10402 v h) (neg2 b61) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b8 : v 8 := u3x2 h.g25.c2193 (neg2 b414) (neg2 b341)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  have b35 : v 35 := u3x2 h.g29.c2555 (neg2 b508) (neg2 b61)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b421 : ¬ v 421 := u2x0 h.g25.c2213 b281
  have b429 : ¬ v 429 := u2x0 h.g25.c2235 b281
  have b422 : v 422 := u5x3 (d9905 v h) (neg2 b61) (neg2 b377) b6 b421
  have b430 : v 430 := u5x3 (d9912 v h) b60 (neg2 b379) b10 b429
  have b51 : v 51 := u2x1 h.g25.c2218 (neg2 b422)
  have b53 : v 53 := u2x1 h.g25.c2240 (neg2 b430)
  have b37 : ¬ v 37 := u4x1 h.g6.c547 (neg2 b35) (neg2 b51) (neg2 b53)
  have b19 : ¬ v 19 := u4x0 h.g4.c407 (neg2 b21) (neg2 b51) (neg2 b53)
  have b612 : ¬ v 612 := u3x0 h.g39.c3441 (neg2 b63) b37
  have b17 : v 17 := u8x1 (d11293 v h) b19 (neg2 b374) b69 b550 b578 (neg2 b444) b70
  have b49 : ¬ v 49 := u4x2 h.g4.c396 (neg2 b17) (neg2 b21) (neg2 b53)
  have b418 : ¬ v 418 := u2x0 h.g25.c2207 b49
  have b482 : ¬ v 482 := u2x0 h.g28.c2459 b49
  have b3 : v 3 := u4x1 (d9728 v h) b60 b418 b417
  have b20 : ¬ v 20 := u4x3 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b17)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b62 : ¬ v 62 := u3x1 h.g26.c2303 (neg2 b444) b20
  have b208 : v 208 := u6x3 (d10511 v h) b476 b475 (neg2 b508) b207 b206
  have b25 : v 25 := u4x1 (d9756 v h) b62 b481 b482
  have b243 : ¬ v 243 := u5x2 (d10494 v h) b476 b475 (neg2 b508) (neg2 b208)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b614 : v 614 := u5x2 (d10274 v h) (neg2 b275) b33 b612 (neg2 b102)
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b16 : v 16 := u3x2 h.g25.c2197 (neg2 b414) (neg2 b365)
  have b32 : v 32 := u5x0 (d10363 v h) (neg2 b365) b477 b476 b475
  exact u4x4 h.g2.c203 (neg2 b3) (neg2 b16) (neg2 b25) (neg2 b32)

theorem d15334 (v : Nat → Prop) (h : Inputs v) : ¬ v 576 ∨ ¬ v 508 ∨ ¬ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b576 : v 576 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b35 : v 35 := u3x2 h.g29.c2555 (neg2 b508) (neg2 b61)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b19 : v 19 := u3x2 h.g35.c3060 (neg2 b576) (neg2 b61)
  have b23 : v 23 := u3x2 h.g26.c2306 (neg2 b444) (neg2 b65)
  have b39 : v 39 := u3x2 h.g29.c2558 (neg2 b508) (neg2 b65)
  exact u4x4 h.g4.c353 (neg2 b19) (neg2 b23) (neg2 b35) (neg2 b39)

theorem d15335 (v : Nat → Prop) (h : Inputs v) : ¬ v 414 ∨ v 6 ∨ v 477 ∨ ¬ v 508 ∨ v 4 ∨ v 10 ∨ v 33 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b444 : v 444 := u7x0 (d15324 v h) b4 b10 b33 b18 b69 b476
  have b576 : ¬ v 576 := u3x0 (d15334 v h) (neg2 b508) (neg2 b444)
  have b548 : ¬ v 548 := u3x0 (d15331 v h) (neg2 b508) (neg2 b444)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b68 : v 68 := u4x1 (d10402 v h) (neg2 b61) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b591 : ¬ v 591 := u2x0 h.g36.c3207 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b547 : ¬ v 547 := u3x0 h.g31.c2753 (neg2 b376) b18
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b375 : ¬ v 375 := u22x0 (d15332 v h) (neg2 b414) b6 b477 b548 (neg2 b21) (neg2 b508) b591 b579 (neg2 b379) b475 (neg2 b377) (neg2 b381) b60 b79 (neg2 b61) b4 b10 b33 b59 b18 b476
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b550 : ¬ v 550 := u3x0 h.g32.c2778 (neg2 b329) b18
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b281 : v 281 := u15x0 (d15333 v h) (neg2 b374) b550 b578 (neg2 b414) b6 b477 (neg2 b508) b60 (neg2 b444) b10 b33 b70 b69 b476
  have b86 : ¬ v 86 := u6x2 (d10147 v h) (neg2 b281) b18 b548 b547 b550
  have b93 : ¬ v 93 := u6x5 (d10200 v h) (neg2 b281) b18 b576 b578 b575
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  exact u3x3 (d10334 v h) (neg2 b75) b172 b173

theorem d15336 (v : Nat → Prop) (h : Inputs v) : ¬ v 329 ∨ ¬ v 281 ∨ v 6 ∨ v 576 ∨ v 548 ∨ ¬ v 376 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b547 : ¬ v 547 := u3x0 h.g31.c2753 (neg2 b376) b18
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b550 : ¬ v 550 := u3x0 h.g32.c2778 (neg2 b329) b18
  have b93 : ¬ v 93 := u6x5 (d10200 v h) (neg2 b281) b18 b576 b578 b575
  have b86 : ¬ v 86 := u6x2 (d10147 v h) (neg2 b281) b18 b548 b547 b550
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  exact u3x3 (d10332 v h) b6 b172 b173

theorem d15337 (v : Nat → Prop) (h : Inputs v) : ¬ v 375 ∨ v 414 ∨ v 6 ∨ v 576 ∨ v 544 ∨ ¬ v 508 ∨ v 206 ∨ ¬ v 68 ∨ ¬ v 73 ∨ v 60 ∨ v 4 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b543 : ¬ v 543 := u3x0 h.g31.c2712 (neg2 b376) b4
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b136 : ¬ v 136 := u5x3 (d10499 v h) b414 b411 (neg2 b68) (neg2 b375)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b8 : v 8 := u8x1 (d13505 v h) b544 (neg2 b378) b476 b475 b4 (neg2 b85) b60
  have b546 : v 546 := u6x2 (d10140 v h) (neg2 b281) b4 b544 b543 (neg2 b85)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u6x0 (d13048 v h) (neg2 b508) b476 b207 (neg2 b173) b206
  have b3 : v 3 := u3x2 h.g31.c2736 (neg2 b546) (neg2 b323)
  have b578 : v 578 := u6x3 (d10200 v h) (neg2 b281) b18 b576 b575 (neg2 b93)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b17 : v 17 := u3x2 h.g35.c3074 (neg2 b578) (neg2 b323)
  exact u4x4 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b17) (neg2 b20)

theorem d15339 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ v 277 ∨ v 17 ∨ v 44 ∨ ¬ v 86 ∨ ¬ v 275 ∨ ¬ v 508 ∨ v 475 ∨ v 242 ∨ v 241 ∨ v 276 ∨ v 33 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b277 : ¬ v 277 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b276 : ¬ v 276 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b243 : ¬ v 243 := u5x2 (d10494 v h) b476 b475 (neg2 b508) (neg2 b208)
  have b96 : ¬ v 96 := u3x1 h.g12.c1048 (neg2 b208) b44
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b279 : ¬ v 279 := u2x0 h.g15.c1319 b96
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  exact u7x7 (d10009 v h) b17 (neg2 b86) b280 b277 b276 b279 (neg2 b275)

theorem d15340 (v : Nat → Prop) (h : Inputs v) : ¬ v 86 ∨ ¬ v 3 ∨ ¬ v 275 ∨ v 612 ∨ v 584 ∨ ¬ v 45 ∨ ¬ v 281 ∨ v 477 ∨ v 548 ∨ ¬ v 21 ∨ ¬ v 35 ∨ ¬ v 508 ∨ ¬ v 58 ∨ v 206 ∨ v 242 ∨ v 241 ∨ v 276 ∨ ¬ v 74 ∨ v 60 ∨ v 33 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b584 : ¬ v 584 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b276 : ¬ v 276 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b547 : ¬ v 547 := u3x0 h.g31.c2753 (neg2 b376) b18
  have b550 : v 550 := u6x5 (d10147 v h) (neg2 b281) b18 (neg2 b86) b548 b547
  have b353 : v 353 := u2x1 h.g32.c2776 (neg2 b550)
  have b20 : v 20 := u3x2 h.g32.c2780 (neg2 b550) (neg2 b341)
  have b30 : v 30 := u5x0 (d10365 v h) (neg2 b353) b477 b476 b475
  have b44 : ¬ v 44 := u4x2 h.g4.c383 (neg2 b20) (neg2 b21) (neg2 b45)
  have b393 : ¬ v 393 := u2x0 h.g23.c2100 b44
  have b425 : ¬ v 425 := u2x0 h.g25.c2226 b44
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b8 : v 8 := u5x2 (d9908 v h) b60 (neg2 b378) b426 b425
  have b1 : ¬ v 1 := u4x0 h.g0.c3 (neg2 b7) (neg2 b3) (neg2 b8)
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b208 : ¬ v 208 := u13x0 (d15339 v h) b277 b17 b44 (neg2 b86) (neg2 b275) (neg2 b508) b475 b242 b241 b276 b33 b476
  have b207 : v 207 := u6x4 (d10511 v h) b476 b475 (neg2 b508) b208 b206
  have b27 : v 27 := u3x1 (d9049 v h) (neg2 b207) (neg2 b74)
  have b38 : ¬ v 38 := u4x3 h.g5.c436 (neg2 b27) (neg2 b30) (neg2 b35)
  have b614 : ¬ v 614 := u3x0 h.g39.c3458 (neg2 b353) b38
  have b586 : ¬ v 586 := u3x0 h.g36.c3161 (neg2 b353) b38
  have b102 : ¬ v 102 := u5x4 (d10274 v h) (neg2 b275) b33 b614 b612
  have b95 : ¬ v 95 := u5x3 (d10484 v h) (neg2 b275) b33 b586 b584
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  exact u2x2 h.g13.c1181 (neg2 b243) b95

theorem d15341 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 477 ∨ ¬ v 508 ∨ v 4 ∨ v 10 ∨ v 33 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b444 : v 444 := u7x0 (d15324 v h) b4 b10 b33 b18 b69 b476
  have b576 : ¬ v 576 := u3x0 (d15334 v h) (neg2 b508) (neg2 b444)
  have b548 : ¬ v 548 := u3x0 (d15331 v h) (neg2 b508) (neg2 b444)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b35 : v 35 := u3x2 h.g29.c2555 (neg2 b508) (neg2 b61)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b68 : v 68 := u4x1 (d10402 v h) (neg2 b61) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b276 : ¬ v 276 := u2x0 h.g14.c1292 (neg2 b61)
  have b74 : v 74 := u2x0 h.g11.c1006 (neg2 b61)
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b414 : ¬ v 414 := u10x0 (d15335 v h) b6 b477 (neg2 b508) b4 b10 b33 b18 b69 b476
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b329 : ¬ v 329 := u7x0 (d15336 v h) (neg2 b281) b6 b576 b548 (neg2 b376) b18
  have b422 : ¬ v 422 := u2x0 h.g25.c2216 b329
  have b430 : ¬ v 430 := u2x0 h.g25.c2238 b329
  have b421 : v 421 := u5x4 (d9904 v h) b60 (neg2 b377) b6 b422
  have b429 : v 429 := u5x4 (d9912 v h) b60 (neg2 b379) b10 b430
  have b43 : v 43 := u2x1 h.g25.c2215 (neg2 b421)
  have b45 : v 45 := u2x1 h.g25.c2237 (neg2 b429)
  have b37 : ¬ v 37 := u4x1 h.g6.c519 (neg2 b35) (neg2 b43) (neg2 b45)
  have b584 : ¬ v 584 := u3x0 h.g36.c3144 (neg2 b63) b37
  have b612 : ¬ v 612 := u3x0 h.g39.c3441 (neg2 b63) b37
  have b375 : ¬ v 375 := u13x0 (d15337 v h) b414 b6 b576 b544 (neg2 b508) b206 (neg2 b68) (neg2 b73) b60 b4 b18 b476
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

theorem d15342 (v : Nat → Prop) (h : Inputs v) : ¬ v 375 ∨ ¬ v 414 ∨ ¬ v 6 ∨ v 477 ∨ v 548 ∨ ¬ v 21 ∨ ¬ v 508 ∨ v 579 ∨ ¬ v 379 ∨ v 475 ∨ ¬ v 381 ∨ v 60 ∨ ¬ v 61 ∨ v 10 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b381 : v 381 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b550 : ¬ v 550 := u3x0 h.g32.c2778 (neg2 b329) b18
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b8 : v 8 := u3x2 h.g25.c2193 (neg2 b414) (neg2 b341)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b547 : ¬ v 547 := u3x0 h.g31.c2753 (neg2 b376) b18
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b74 : v 74 := u2x0 h.g11.c1006 (neg2 b61)
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b7 : v 7 := u3x2 h.g23.c2067 (neg2 b375) (neg2 b341)
  have b5 : ¬ v 5 := u5x3 (d7718 v h) (neg2 b341) (neg2 b414) (neg2 b375) (neg2 b6)
  have b359 : ¬ v 359 := u5x0 (d15254 v h) (neg2 b8) (neg2 b7) (neg2 b414) (neg2 b375)
  have b3 : v 3 := u3x2 h.g25.c2191 (neg2 b414) (neg2 b323)
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b582 : ¬ v 582 := u2x0 h.g35.c3114 b359
  have b27 : ¬ v 27 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b25)
  have b207 : ¬ v 207 := u3x0 (d9049 v h) b27 (neg2 b74)
  have b580 : ¬ v 580 := u3x0 h.g35.c3101 (neg2 b61) b27
  have b208 : v 208 := u6x3 (d10511 v h) b476 b475 (neg2 b508) b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b173 : ¬ v 173 := u3x0 h.g10.c908 (neg2 b94) b27
  have b311 : v 311 := u5x0 (d10207 v h) b582 b579 (neg2 b94) b580
  have b172 : v 172 := u3x1 (d10333 v h) b5 b173
  have b405 : ¬ v 405 := u2x0 h.g24.c2132 (neg2 b311)
  have b437 : ¬ v 437 := u2x0 h.g25.c2258 (neg2 b311)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b55 : v 55 := u8x0 (d15250 v h) b405 (neg2 b8) (neg2 b7) b437 b60 (neg2 b381) b59
  have b281 : ¬ v 281 := u6x0 (d10147 v h) b18 (neg2 b86) b548 b547 b550
  have b23 : v 23 := u6x0 (d10144 v h) (neg2 b311) (neg2 b86) b548 b547 b550
  have b53 : ¬ v 53 := u4x2 h.g5.c416 (neg2 b21) (neg2 b23) (neg2 b55)
  have b429 : ¬ v 429 := u2x0 h.g25.c2235 b281
  have b430 : ¬ v 430 := u2x0 h.g25.c2240 b53
  exact u5x5 (d9912 v h) b60 (neg2 b379) b10 b430 b429

theorem d15343 (v : Nat → Prop) (h : Inputs v) : ¬ v 172 ∨ ¬ v 53 ∨ ¬ v 374 ∨ ¬ v 26 ∨ v 550 ∨ ¬ v 414 ∨ ¬ v 6 ∨ ¬ v 341 ∨ ¬ v 508 ∨ v 547 ∨ ¬ v 68 ∨ ¬ v 444 ∨ v 138 := by
  apply Classical.byContradiction
  intro rejected
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b481 : ¬ v 481 := u2x0 h.g28.c2455 (neg2 b275)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b35 : v 35 := u3x2 h.g29.c2555 (neg2 b508) (neg2 b61)
  have b8 : v 8 := u3x2 h.g25.c2193 (neg2 b414) (neg2 b341)
  have b36 : ¬ v 36 := u4x3 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b35)
  have b62 : ¬ v 62 := u3x1 h.g29.c2556 (neg2 b508) b36
  have b548 : ¬ v 548 := u3x0 (d15331 v h) (neg2 b508) (neg2 b444)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b137 : ¬ v 137 := u4x0 h.g41.c3723 (neg2 b172) (neg2 b414) (neg2 b444)
  have b305 : v 305 := u5x0 (d10143 v h) (neg2 b86) b548 b547 b550
  have b17 : v 17 := u5x1 (d10477 v h) (neg2 b275) (neg2 b86) b548 b550
  have b136 : v 136 := u4x2 (d10384 v h) (neg2 b63) b137 b138
  have b11 : v 11 := u3x2 h.g23.c2061 (neg2 b374) (neg2 b305)
  have b49 : ¬ v 49 := u4x2 h.g4.c396 (neg2 b17) (neg2 b21) (neg2 b53)
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b30 : ¬ v 30 := u4x3 h.g0.c67 (neg2 b2) (neg2 b11) (neg2 b26)
  have b482 : ¬ v 482 := u2x0 h.g28.c2459 b49
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b25 : v 25 := u4x1 (d9756 v h) b62 b481 b482
  have b27 : ¬ v 27 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b25)
  have b28 : ¬ v 28 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b25)
  have b29 : ¬ v 29 := u4x3 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b25)
  have b580 : ¬ v 580 := u3x0 h.g35.c3101 (neg2 b61) b27
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  have b208 : v 208 := u6x0 (d10536 v h) b29 b27 (neg2 b172) b206 b242
  have b94 : ¬ v 94 := u6x4 (d10211 v h) b30 (neg2 b305) b582 b579 b580
  exact u2x2 h.g12.c1043 (neg2 b208) b94

theorem d15344 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ ¬ v 374 ∨ ¬ v 26 ∨ v 550 ∨ v 578 ∨ ¬ v 414 ∨ ¬ v 6 ∨ ¬ v 341 ∨ ¬ v 508 ∨ v 547 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 444 ∨ v 138 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b417 : ¬ v 417 := u2x0 h.g25.c2203 (neg2 b275)
  have b8 : v 8 := u3x2 h.g25.c2193 (neg2 b414) (neg2 b341)
  have b576 : ¬ v 576 := u3x0 (d15334 v h) (neg2 b508) (neg2 b444)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b172 : ¬ v 172 := u13x0 (d15343 v h) (neg2 b53) (neg2 b374) (neg2 b26) b550 (neg2 b414) (neg2 b6) (neg2 b341) (neg2 b508) b547 (neg2 b68) (neg2 b444) b138
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u6x0 (d13048 v h) (neg2 b508) b476 b207 (neg2 b173) b206
  have b17 : v 17 := u5x1 (d10482 v h) (neg2 b275) b576 b578 (neg2 b93)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b49 : ¬ v 49 := u4x2 h.g4.c396 (neg2 b17) (neg2 b21) (neg2 b53)
  have b3 : ¬ v 3 := u4x0 h.g2.c171 (neg2 b8) (neg2 b17) (neg2 b20)
  have b418 : ¬ v 418 := u2x0 h.g25.c2207 b49
  exact u4x4 (d9728 v h) b60 b3 b418 b417

theorem d15345 (v : Nat → Prop) (h : Inputs v) : ¬ v 414 ∨ ¬ v 6 ∨ v 477 ∨ ¬ v 508 ∨ ¬ v 444 ∨ v 10 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b68 : v 68 := u4x1 (d10402 v h) (neg2 b61) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b576 : ¬ v 576 := u3x0 (d15334 v h) (neg2 b508) (neg2 b444)
  have b548 : ¬ v 548 := u3x0 (d15331 v h) (neg2 b508) (neg2 b444)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b547 : ¬ v 547 := u3x0 h.g31.c2753 (neg2 b376) b18
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b550 : ¬ v 550 := u3x0 h.g32.c2778 (neg2 b329) b18
  have b26 : v 26 := u5x0 (d10361 v h) (neg2 b329) b477 b476 b475
  have b375 : ¬ v 375 := u17x0 (d15342 v h) (neg2 b414) (neg2 b6) b477 b548 (neg2 b21) (neg2 b508) b579 (neg2 b379) b475 (neg2 b381) b60 (neg2 b61) b10 b59 b18 b476
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b53 : ¬ v 53 := u15x0 (d15344 v h) (neg2 b374) (neg2 b26) b550 b578 (neg2 b414) (neg2 b6) (neg2 b341) (neg2 b508) b547 (neg2 b68) b60 (neg2 b444) b138 b476
  have b430 : ¬ v 430 := u2x0 h.g25.c2240 b53
  have b429 : v 429 := u5x4 (d9912 v h) b60 (neg2 b379) b10 b430
  have b281 : v 281 := u2x1 h.g25.c2235 (neg2 b429)
  have b93 : ¬ v 93 := u6x5 (d10200 v h) (neg2 b281) b18 b576 b578 b575
  have b86 : ¬ v 86 := u6x2 (d10147 v h) (neg2 b281) b18 b548 b547 b550
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  exact u6x6 (d10515 v h) b69 b70 b172 b173 (neg2 b444) (neg2 b374)

theorem d15346 (v : Nat → Prop) (h : Inputs v) : ¬ v 375 ∨ v 414 ∨ ¬ v 6 ∨ v 477 ∨ v 544 ∨ ¬ v 508 ∨ ¬ v 68 ∨ ¬ v 444 ∨ v 4 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b543 : ¬ v 543 := u3x0 h.g31.c2712 (neg2 b376) b4
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b136 : ¬ v 136 := u5x3 (d10499 v h) b414 b411 (neg2 b68) (neg2 b375)
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b172 : ¬ v 172 := u5x3 (d13485 v h) (neg2 b444) b411 (neg2 b137) b60
  have b546 : v 546 := u6x2 (d10140 v h) (neg2 b281) b4 b544 b543 (neg2 b85)
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b3 : v 3 := u3x2 h.g31.c2736 (neg2 b546) (neg2 b323)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u6x0 (d13048 v h) (neg2 b508) b476 b207 (neg2 b173) b206
  have b27 : ¬ v 27 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b25)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  exact u3x3 h.g10.c908 (neg2 b173) (neg2 b94) b27

theorem d15347 (v : Nat → Prop) (h : Inputs v) : ¬ v 86 ∨ ¬ v 3 ∨ ¬ v 275 ∨ ¬ v 281 ∨ ¬ v 6 ∨ v 477 ∨ v 548 ∨ ¬ v 21 ∨ ¬ v 508 ∨ ¬ v 58 ∨ v 206 ∨ v 242 ∨ v 241 ∨ v 276 ∨ ¬ v 74 ∨ v 60 ∨ v 10 ∨ v 33 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b276 : ¬ v 276 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b547 : ¬ v 547 := u3x0 h.g31.c2753 (neg2 b376) b18
  have b550 : v 550 := u6x5 (d10147 v h) (neg2 b281) b18 (neg2 b86) b548 b547
  have b353 : v 353 := u2x1 h.g32.c2776 (neg2 b550)
  have b329 : ¬ v 329 := u3x1 h.g32.c2778 (neg2 b550) b18
  have b20 : v 20 := u3x2 h.g32.c2780 (neg2 b550) (neg2 b341)
  have b434 : ¬ v 434 := u2x0 h.g25.c2250 (neg2 b353)
  have b30 : v 30 := u5x0 (d10365 v h) (neg2 b353) b477 b476 b475
  have b430 : ¬ v 430 := u2x0 h.g25.c2238 b329
  have b429 : v 429 := u5x4 (d9912 v h) b60 (neg2 b379) b10 b430
  have b45 : v 45 := u2x1 h.g25.c2237 (neg2 b429)
  have b44 : ¬ v 44 := u4x2 h.g4.c383 (neg2 b20) (neg2 b21) (neg2 b45)
  have b393 : ¬ v 393 := u2x0 h.g23.c2100 b44
  have b425 : ¬ v 425 := u2x0 h.g25.c2226 b44
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b8 : v 8 := u5x2 (d9908 v h) b60 (neg2 b378) b426 b425
  have b5 : ¬ v 5 := u4x0 h.g0.c14 (neg2 b7) (neg2 b6) (neg2 b8)
  have b1 : ¬ v 1 := u4x0 h.g0.c3 (neg2 b7) (neg2 b3) (neg2 b8)
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b323 : ¬ v 323 := u3x1 h.g32.c2777 (neg2 b550) b17
  have b208 : ¬ v 208 := u13x0 (d15339 v h) b277 b17 b44 (neg2 b86) (neg2 b275) (neg2 b508) b475 b242 b241 b276 b33 b476
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b207 : v 207 := u6x4 (d10511 v h) b476 b475 (neg2 b508) b208 b206
  have b389 : v 389 := u5x4 (d9716 v h) b59 (neg2 b377) b390 b5
  have b27 : v 27 := u3x1 (d9049 v h) (neg2 b207) (neg2 b74)
  have b43 : v 43 := u2x1 h.g23.c2089 (neg2 b389)
  have b12 : ¬ v 12 := u4x1 h.g2.c212 (neg2 b6) (neg2 b27) (neg2 b30)
  have b46 : ¬ v 46 := u4x3 h.g5.c464 (neg2 b27) (neg2 b30) (neg2 b43)
  have b433 : v 433 := u5x4 (d9916 v h) b60 (neg2 b380) b12 b434
  exact u2x2 h.g25.c2248 (neg2 b433) b46

theorem d15348 (v : Nat → Prop) (h : Inputs v) : ¬ v 612 ∨ ¬ v 508 ∨ ¬ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b612 : v 612 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b37 : v 37 := u3x2 h.g39.c3441 (neg2 b612) (neg2 b63)
  exact u5x5 (d4275 v h) (neg2 b66) (neg2 b508) (neg2 b444) (neg2 b21) (neg2 b37)

theorem d15349 (v : Nat → Prop) (h : Inputs v) : ¬ v 86 ∨ v 327 ∨ v 23 ∨ v 325 ∨ v 17 ∨ ¬ v 323 ∨ v 584 ∨ v 550 ∨ v 548 ∨ v 547 ∨ v 242 ∨ v 241 ∨ v 324 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b327 : ¬ v 327 := fun z => rejected (Or.inr (Or.inl z))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b325 : ¬ v 325 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b584 : ¬ v 584 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b324 : ¬ v 324 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b586 : ¬ v 586 := u3x0 h.g36.c3156 (neg2 b323) b33
  have b583 : ¬ v 583 := u2x0 (d8439 v h) b33
  have b328 : v 328 := u7x2 (d10065 v h) b17 (neg2 b86) b325 b324 b327 (neg2 b323)
  have b311 : ¬ v 311 := u6x1 (d10144 v h) b23 (neg2 b86) b548 b547 b550
  have b102 : ¬ v 102 := u3x1 h.g19.c1703 (neg2 b328) b33
  have b95 : ¬ v 95 := u5x2 (d10215 v h) b311 b586 b584 b583
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  exact u2x2 h.g13.c1181 (neg2 b243) b95

theorem d15350 (v : Nat → Prop) (h : Inputs v) : ¬ v 323 ∨ ¬ v 53 ∨ ¬ v 51 ∨ v 437 ∨ v 550 ∨ v 578 ∨ ¬ v 414 ∨ ¬ v 293 ∨ ¬ v 508 ∨ v 547 ∨ v 575 ∨ ¬ v 58 ∨ v 60 ∨ ¬ v 444 ∨ v 33 ∨ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b437 : ¬ v 437 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  have b576 : ¬ v 576 := u3x0 (d15334 v h) (neg2 b508) (neg2 b444)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b548 : ¬ v 548 := u3x0 (d15331 v h) (neg2 b508) (neg2 b444)
  have b20 : v 20 := u8x7 (d11670 v h) (neg2 b293) b550 b578 b576 b548 (neg2 b75) (neg2 b378)
  have b52 : ¬ v 52 := u4x2 h.g4.c411 (neg2 b20) (neg2 b21) (neg2 b53)
  have b426 : ¬ v 426 := u2x0 h.g25.c2229 b52
  have b8 : v 8 := u5x2 (d9908 v h) b60 (neg2 b378) b426 b425
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b394 : ¬ v 394 := u2x0 h.g23.c2103 b52
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b35 : v 35 := u3x2 h.g29.c2555 (neg2 b508) (neg2 b61)
  have b37 : ¬ v 37 := u4x1 h.g6.c547 (neg2 b35) (neg2 b51) (neg2 b53)
  have b584 : ¬ v 584 := u3x0 h.g36.c3144 (neg2 b63) b37
  have b612 : ¬ v 612 := u3x0 (d15348 v h) (neg2 b508) (neg2 b444)
  have b591 : ¬ v 591 := u2x0 h.g36.c3207 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b324 : ¬ v 324 := u2x0 h.g19.c1664 (neg2 b61)
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  have b3 : v 3 := u3x2 h.g25.c2191 (neg2 b414) (neg2 b323)
  have b405 : ¬ v 405 := u6x0 (d15328 v h) b612 b584 (neg2 b323) (neg2 b75) b33
  have b1 : ¬ v 1 := u4x0 h.g0.c3 (neg2 b7) (neg2 b3) (neg2 b8)
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b55 : v 55 := u8x0 (d15250 v h) b405 (neg2 b8) (neg2 b7) b437 b60 (neg2 b381) b59
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b23 : ¬ v 23 := u4x1 h.g5.c416 (neg2 b21) (neg2 b53) (neg2 b55)
  have b39 : ¬ v 39 := u4x1 h.g6.c549 (neg2 b35) (neg2 b51) (neg2 b55)
  have b65 : ¬ v 65 := u3x1 h.g26.c2306 (neg2 b444) b23
  have b592 : ¬ v 592 := u2x0 h.g36.c3221 b65
  have b97 : ¬ v 97 := u5x2 (d10232 v h) b52 (neg2 b293) b592 b591
  have b327 : ¬ v 327 := u2x0 h.g19.c1691 b97
  have b86 : ¬ v 86 := u14x0 (d15349 v h) b327 b23 b325 b17 (neg2 b323) b584 b550 b548 b547 b242 b241 b324 b33
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u5x0 (d8977 v h) (neg2 b53) (neg2 b51) (neg2 b173) (neg2 b61)
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  exact u5x5 (d10277 v h) b39 (neg2 b311) b614 b612 (neg2 b102)

theorem d15351 (v : Nat → Prop) (h : Inputs v) : ¬ v 414 ∨ ¬ v 293 ∨ v 6 ∨ ¬ v 508 ∨ ¬ v 444 ∨ v 10 ∨ v 33 ∨ v 18 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b576 : ¬ v 576 := u3x0 (d15334 v h) (neg2 b508) (neg2 b444)
  have b548 : ¬ v 548 := u3x0 (d15331 v h) (neg2 b508) (neg2 b444)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b68 : v 68 := u4x1 (d10402 v h) (neg2 b61) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b547 : ¬ v 547 := u3x0 h.g31.c2753 (neg2 b376) b18
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b550 : ¬ v 550 := u3x0 h.g32.c2778 (neg2 b329) b18
  have b281 : ¬ v 281 := u7x1 (d15336 v h) (neg2 b329) b6 b576 b548 (neg2 b376) b18
  have b20 : v 20 := u8x7 (d11670 v h) (neg2 b293) b550 b578 b576 b548 (neg2 b75) (neg2 b378)
  have b417 : ¬ v 417 := u2x0 h.g25.c2202 b281
  have b421 : ¬ v 421 := u2x0 h.g25.c2213 b281
  have b429 : ¬ v 429 := u2x0 h.g25.c2235 b281
  have b437 : ¬ v 437 := u2x0 h.g25.c2257 b281
  have b422 : v 422 := u5x3 (d9905 v h) (neg2 b61) (neg2 b377) b6 b421
  have b430 : v 430 := u5x3 (d9912 v h) b60 (neg2 b379) b10 b429
  have b51 : v 51 := u2x1 h.g25.c2218 (neg2 b422)
  have b53 : v 53 := u2x1 h.g25.c2240 (neg2 b430)
  have b19 : ¬ v 19 := u4x0 h.g4.c407 (neg2 b21) (neg2 b51) (neg2 b53)
  have b52 : ¬ v 52 := u4x2 h.g4.c411 (neg2 b20) (neg2 b21) (neg2 b53)
  have b426 : ¬ v 426 := u2x0 h.g25.c2229 b52
  have b8 : v 8 := u5x2 (d9908 v h) b60 (neg2 b378) b426 b425
  have b323 : ¬ v 323 := u16x0 (d15350 v h) (neg2 b53) (neg2 b51) b437 b550 b578 (neg2 b414) (neg2 b293) (neg2 b508) b547 b575 (neg2 b58) b60 (neg2 b444) b33 b59
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b17 : v 17 := u8x1 (d11293 v h) b19 (neg2 b374) b69 b550 b578 (neg2 b444) b70
  have b49 : ¬ v 49 := u4x2 h.g4.c396 (neg2 b17) (neg2 b21) (neg2 b53)
  have b3 : ¬ v 3 := u4x0 h.g2.c171 (neg2 b8) (neg2 b17) (neg2 b20)
  have b418 : ¬ v 418 := u2x0 h.g25.c2207 b49
  exact u4x4 (d9728 v h) b60 b3 b418 b417

theorem d15352 (v : Nat → Prop) (h : Inputs v) : ¬ v 323 ∨ v 584 ∨ ¬ v 275 ∨ v 612 ∨ ¬ v 75 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b584 : ¬ v 584 := fun z => rejected (Or.inr (Or.inl z))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b586 : ¬ v 586 := u3x0 h.g36.c3156 (neg2 b323) b33
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  have b95 : ¬ v 95 := u5x3 (d10484 v h) (neg2 b275) b33 b586 b584
  have b102 : ¬ v 102 := u5x4 (d10274 v h) (neg2 b275) b33 b614 b612
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  exact u4x4 (d10000 v h) b102 b243 b242 b241

theorem d15353 (v : Nat → Prop) (h : Inputs v) : ¬ v 355 ∨ ¬ v 78 ∨ ¬ v 7 ∨ ¬ v 8 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b355 : v 355 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b12 : v 12 := u3x2 h.g21.c1904 (neg2 b355) (neg2 b78)
  have b11 : v 11 := u3x2 h.g21.c1903 (neg2 b355) (neg2 b58)
  exact u4x4 h.g0.c20 (neg2 b7) (neg2 b11) (neg2 b8) (neg2 b12)

theorem d15354 (v : Nat → Prop) (h : Inputs v) : v 51 ∨ v 355 ∨ ¬ v 353 ∨ v 311 ∨ ¬ v 7 ∨ ¬ v 2 ∨ ¬ v 281 ∨ ¬ v 293 ∨ v 591 ∨ v 619 ∨ ¬ v 61 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : ¬ v 51 := fun z => rejected (Or.inl z)
  have b355 : ¬ v 355 := fun z => rejected (Or.inr (Or.inl z))
  have b353 : v 353 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b311 : ¬ v 311 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b591 : ¬ v 591 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b619 : ¬ v 619 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b354 : ¬ v 354 := u2x0 h.g21.c1889 (neg2 b61)
  have b620 : ¬ v 620 := u3x0 h.g39.c3522 (neg2 b61) b51
  have b592 : ¬ v 592 := u3x0 h.g36.c3225 (neg2 b61) b51
  have b97 : ¬ v 97 := u4x1 (d10231 v h) b311 b592 b591
  have b358 : v 358 := u5x4 (d10098 v h) b97 b354 b355 (neg2 b353)
  have b104 : v 104 := u2x1 h.g21.c1924 (neg2 b358)
  have b50 : v 50 := u5x1 (d10291 v h) (neg2 b281) (neg2 b104) b620 b619
  have b52 : v 52 := u5x0 (d10288 v h) (neg2 b293) (neg2 b104) b620 b619
  exact u4x4 h.g1.c149 (neg2 b2) (neg2 b7) (neg2 b50) (neg2 b52)

theorem d15355 (v : Nat → Prop) (h : Inputs v) : v 173 ∨ ¬ v 45 ∨ ¬ v 43 ∨ v 311 ∨ ¬ v 7 ∨ ¬ v 2 ∨ ¬ v 8 ∨ ¬ v 281 ∨ ¬ v 293 ∨ v 6 ∨ v 548 ∨ ¬ v 63 ∨ v 547 ∨ ¬ v 58 ∨ ¬ v 61 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : ¬ v 173 := fun z => rejected (Or.inl z)
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b311 : ¬ v 311 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b591 : ¬ v 591 := u2x0 h.g36.c3207 (neg2 b58)
  have b619 : ¬ v 619 := u2x0 h.g39.c3504 (neg2 b58)
  have b354 : ¬ v 354 := u2x0 h.g21.c1889 (neg2 b61)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : ¬ v 137 := u3x2 (d9424 v h) b6 b173
  have b172 : v 172 := u3x1 (d10332 v h) b6 b173
  have b136 : v 136 := u4x2 (d10384 v h) (neg2 b63) b137 b138
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b550 : v 550 := u6x5 (d10147 v h) (neg2 b281) b18 (neg2 b86) b548 b547
  have b353 : v 353 := u2x1 h.g32.c2776 (neg2 b550)
  have b355 : ¬ v 355 := u5x0 (d15353 v h) (neg2 b78) (neg2 b7) (neg2 b8) (neg2 b58)
  have b51 : v 51 := u11x0 (d15354 v h) b355 (neg2 b353) b311 (neg2 b7) (neg2 b2) (neg2 b281) (neg2 b293) b591 b619 (neg2 b61)
  have b53 : ¬ v 53 := u4x3 h.g6.c575 (neg2 b43) (neg2 b45) (neg2 b51)
  have b592 : ¬ v 592 := u3x0 h.g36.c3227 (neg2 b63) b53
  have b620 : ¬ v 620 := u3x0 h.g39.c3524 (neg2 b63) b53
  have b97 : ¬ v 97 := u4x1 (d10231 v h) b311 b592 b591
  have b358 : v 358 := u5x4 (d10098 v h) b97 b354 b355 (neg2 b353)
  have b104 : v 104 := u2x1 h.g21.c1924 (neg2 b358)
  have b50 : v 50 := u5x1 (d10291 v h) (neg2 b281) (neg2 b104) b620 b619
  have b52 : v 52 := u5x0 (d10288 v h) (neg2 b293) (neg2 b104) b620 b619
  exact u4x4 h.g1.c149 (neg2 b2) (neg2 b7) (neg2 b50) (neg2 b52)

theorem d15356 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 508 ∨ v 4 ∨ v 10 ∨ v 33 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b444 : v 444 := u7x0 (d15324 v h) b4 b10 b33 b18 b69 b476
  have b612 : ¬ v 612 := u3x0 (d15348 v h) (neg2 b508) (neg2 b444)
  have b576 : ¬ v 576 := u3x0 (d15334 v h) (neg2 b508) (neg2 b444)
  have b548 : ¬ v 548 := u3x0 (d15331 v h) (neg2 b508) (neg2 b444)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b35 : v 35 := u3x2 h.g29.c2555 (neg2 b508) (neg2 b61)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b68 : v 68 := u4x1 (d10402 v h) (neg2 b61) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b382 : v 382 := u2x0 h.g37.c3248 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b547 : ¬ v 547 := u3x0 h.g31.c2753 (neg2 b376) b18
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b477 : v 477 := u9x1 (d15341 v h) b6 (neg2 b508) b4 b10 b33 b18 b69 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b414 : ¬ v 414 := u9x0 (d15351 v h) (neg2 b293) b6 (neg2 b508) (neg2 b444) b10 b33 b18 b69
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b375 : ¬ v 375 := u13x0 (d15337 v h) b414 b6 b576 b544 (neg2 b508) b206 (neg2 b68) (neg2 b73) b60 b4 b18 b476
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b8 : v 8 := u3x2 h.g24.c2185 (neg2 b413) (neg2 b293)
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b329 : ¬ v 329 := u7x0 (d15336 v h) (neg2 b281) b6 b576 b548 (neg2 b376) b18
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b2 : v 2 := u3x2 h.g23.c2057 (neg2 b374) (neg2 b281)
  have b7 : v 7 := u3x2 h.g23.c2059 (neg2 b374) (neg2 b293)
  have b311 : ¬ v 311 := u5x0 (d15257 v h) (neg2 b7) (neg2 b8) (neg2 b413) (neg2 b374)
  have b422 : ¬ v 422 := u2x0 h.g25.c2216 b329
  have b430 : ¬ v 430 := u2x0 h.g25.c2238 b329
  have b421 : v 421 := u5x4 (d9904 v h) b60 (neg2 b377) b6 b422
  have b429 : v 429 := u5x4 (d9912 v h) b60 (neg2 b379) b10 b430
  have b43 : v 43 := u2x1 h.g25.c2215 (neg2 b421)
  have b45 : v 45 := u2x1 h.g25.c2237 (neg2 b429)
  have b37 : ¬ v 37 := u4x1 h.g6.c519 (neg2 b35) (neg2 b43) (neg2 b45)
  have b584 : ¬ v 584 := u3x0 h.g36.c3144 (neg2 b63) b37
  have b323 : ¬ v 323 := u6x0 (d15352 v h) b584 (neg2 b275) b612 (neg2 b75) b33
  have b410 : ¬ v 410 := u2x0 h.g24.c2145 b323
  have b173 : v 173 := u16x0 (d15355 v h) (neg2 b45) (neg2 b43) b311 (neg2 b7) (neg2 b2) (neg2 b8) (neg2 b281) (neg2 b293) b6 b548 (neg2 b63) b547 (neg2 b58) (neg2 b61) b18
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u6x0 (d13048 v h) (neg2 b508) b476 b207 (neg2 b173) b206
  have b578 : v 578 := u6x3 (d10200 v h) (neg2 b281) b18 b576 b575 (neg2 b93)
  have b243 : ¬ v 243 := u5x2 (d10494 v h) b476 b475 (neg2 b508) (neg2 b208)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b614 : v 614 := u5x2 (d10274 v h) (neg2 b275) b33 b612 (neg2 b102)
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b24 : v 24 := u3x2 h.g35.c3080 (neg2 b578) (neg2 b365)
  have b15 : ¬ v 15 := u4x1 h.g0.c50 (neg2 b7) (neg2 b20) (neg2 b24)
  have b48 : ¬ v 48 := u4x3 h.g4.c389 (neg2 b21) (neg2 b24) (neg2 b45)
  have b409 : v 409 := u5x2 (d9726 v h) b59 (neg2 b382) b410 b15
  exact u2x2 h.g24.c2144 (neg2 b409) b48

theorem d15357 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ ¬ v 375 ∨ ¬ v 6 ∨ ¬ v 508 ∨ ¬ v 444 ∨ v 4 ∨ v 10 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b68 : v 68 := u4x1 (d10402 v h) (neg2 b61) b69 b70
  have b414 : ¬ v 414 := u9x0 (d15345 v h) (neg2 b6) b477 (neg2 b508) (neg2 b444) b10 b18 b69 b476
  exact u11x11 (d15346 v h) (neg2 b375) b414 (neg2 b6) b477 b544 (neg2 b508) (neg2 b68) (neg2 b444) b4 b18 b476

theorem d15358 (v : Nat → Prop) (h : Inputs v) : v 281 ∨ v 550 ∨ v 578 ∨ ¬ v 414 ∨ ¬ v 293 ∨ ¬ v 323 ∨ ¬ v 508 ∨ v 547 ∨ v 575 ∨ ¬ v 58 ∨ v 60 ∨ ¬ v 444 ∨ v 10 ∨ v 33 ∨ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b281 : ¬ v 281 := fun z => rejected (Or.inl z)
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inl z))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b576 : ¬ v 576 := u3x0 (d15334 v h) (neg2 b508) (neg2 b444)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b548 : ¬ v 548 := u3x0 (d15331 v h) (neg2 b508) (neg2 b444)
  have b20 : v 20 := u8x7 (d11670 v h) (neg2 b293) b550 b578 b576 b548 (neg2 b75) (neg2 b378)
  have b3 : v 3 := u3x2 h.g25.c2191 (neg2 b414) (neg2 b323)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  have b591 : ¬ v 591 := u2x0 h.g36.c3207 (neg2 b58)
  have b563 : ¬ v 563 := u2x0 h.g33.c2910 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b619 : ¬ v 619 := u2x0 h.g39.c3504 (neg2 b58)
  have b324 : ¬ v 324 := u2x0 h.g19.c1664 (neg2 b61)
  have b429 : ¬ v 429 := u2x0 h.g25.c2235 b281
  have b437 : ¬ v 437 := u2x0 h.g25.c2257 b281
  have b430 : v 430 := u5x3 (d9912 v h) b60 (neg2 b379) b10 b429
  have b53 : v 53 := u2x1 h.g25.c2240 (neg2 b430)
  have b51 : ¬ v 51 := u16x2 (d15350 v h) (neg2 b323) (neg2 b53) b437 b550 b578 (neg2 b414) (neg2 b293) (neg2 b508) b547 b575 (neg2 b58) b60 (neg2 b444) b33 b59
  have b52 : ¬ v 52 := u4x2 h.g4.c411 (neg2 b20) (neg2 b21) (neg2 b53)
  have b620 : ¬ v 620 := u3x0 h.g39.c3522 (neg2 b61) b51
  have b592 : ¬ v 592 := u3x0 h.g36.c3225 (neg2 b61) b51
  have b564 : ¬ v 564 := u3x0 h.g33.c2928 (neg2 b61) b51
  have b394 : ¬ v 394 := u2x0 h.g23.c2103 b52
  have b426 : ¬ v 426 := u2x0 h.g25.c2229 b52
  have b104 : ¬ v 104 := u5x2 (d10288 v h) b52 (neg2 b293) b620 b619
  have b97 : ¬ v 97 := u5x2 (d10232 v h) b52 (neg2 b293) b592 b591
  have b90 : ¬ v 90 := u5x2 (d10176 v h) b52 (neg2 b293) b564 b563
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b8 : v 8 := u5x2 (d9908 v h) b60 (neg2 b378) b426 b425
  have b328 : ¬ v 328 := u2x0 h.g19.c1698 b104
  have b327 : ¬ v 327 := u2x0 h.g19.c1691 b97
  have b1 : ¬ v 1 := u4x0 h.g0.c3 (neg2 b7) (neg2 b3) (neg2 b8)
  have b325 : v 325 := u6x2 (d10063 v h) b90 b328 b324 b327 (neg2 b323)
  exact u3x3 h.g19.c1678 (neg2 b325) (neg2 b58) b1

theorem d15359 (v : Nat → Prop) (h : Inputs v) : ¬ v 414 ∨ ¬ v 293 ∨ ¬ v 375 ∨ ¬ v 508 ∨ ¬ v 444 ∨ v 10 ∨ v 33 ∨ v 18 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b576 : ¬ v 576 := u3x0 (d15334 v h) (neg2 b508) (neg2 b444)
  have b548 : ¬ v 548 := u3x0 (d15331 v h) (neg2 b508) (neg2 b444)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b547 : ¬ v 547 := u3x0 h.g31.c2753 (neg2 b376) b18
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b68 : v 68 := u4x1 (d10402 v h) (neg2 b61) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b550 : ¬ v 550 := u3x0 h.g32.c2778 (neg2 b329) b18
  have b281 : v 281 := u15x0 (d15358 v h) b550 b578 (neg2 b414) (neg2 b293) (neg2 b323) (neg2 b508) b547 b575 (neg2 b58) b60 (neg2 b444) b10 b33 b59
  have b93 : ¬ v 93 := u6x5 (d10200 v h) (neg2 b281) b18 b576 b578 b575
  have b86 : ¬ v 86 := u6x2 (d10147 v h) (neg2 b281) b18 b548 b547 b550
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  exact u6x6 (d10516 v h) b69 b70 b172 b173 (neg2 b444) (neg2 b375)

theorem d15360 (v : Nat → Prop) (h : Inputs v) : ¬ v 375 ∨ ¬ v 508 ∨ v 4 ∨ v 10 ∨ v 33 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b6 : v 6 := u8x0 (d15356 v h) (neg2 b508) b4 b10 b33 b18 b69 b476
  have b444 : v 444 := u7x0 (d15324 v h) b4 b10 b33 b18 b69 b476
  have b612 : ¬ v 612 := u3x0 (d15348 v h) (neg2 b508) (neg2 b444)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b35 : v 35 := u3x2 h.g29.c2555 (neg2 b508) (neg2 b61)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b68 : v 68 := u4x1 (d10402 v h) (neg2 b61) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  have b477 : v 477 := u10x0 (d15357 v h) (neg2 b375) (neg2 b6) (neg2 b508) (neg2 b444) b4 b10 b18 b69 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b414 : ¬ v 414 := u9x0 (d15359 v h) (neg2 b293) (neg2 b375) (neg2 b508) (neg2 b444) b10 b33 b18 b69
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b136 : ¬ v 136 := u5x3 (d10499 v h) b414 b411 (neg2 b68) (neg2 b375)
  have b8 : v 8 := u3x2 h.g24.c2185 (neg2 b413) (neg2 b293)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b36 : ¬ v 36 := u4x3 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b35)
  have b172 : ¬ v 172 := u5x3 (d13485 v h) (neg2 b444) b411 (neg2 b137) b60
  have b102 : ¬ v 102 := u5x4 (d10276 v h) b36 (neg2 b293) b614 b612
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  exact u2x2 h.g13.c1181 (neg2 b243) b95

theorem d15361 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ ¬ v 275 ∨ ¬ v 6 ∨ ¬ v 508 ∨ ¬ v 444 ∨ v 10 ∨ v 33 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b612 : ¬ v 612 := u3x0 (d15348 v h) (neg2 b508) (neg2 b444)
  have b576 : ¬ v 576 := u3x0 (d15334 v h) (neg2 b508) (neg2 b444)
  have b548 : ¬ v 548 := u3x0 (d15331 v h) (neg2 b508) (neg2 b444)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b35 : v 35 := u3x2 h.g29.c2555 (neg2 b508) (neg2 b61)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b68 : v 68 := u4x1 (d10402 v h) (neg2 b61) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b276 : ¬ v 276 := u2x0 h.g14.c1292 (neg2 b61)
  have b74 : v 74 := u2x0 h.g11.c1006 (neg2 b61)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b414 : ¬ v 414 := u9x0 (d15345 v h) (neg2 b6) b477 (neg2 b508) (neg2 b444) b10 b18 b69 b476
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b3 : v 3 := u3x2 h.g24.c2183 (neg2 b413) (neg2 b275)
  have b86 : ¬ v 86 := u21x0 (d15347 v h) (neg2 b3) (neg2 b275) (neg2 b281) (neg2 b6) b477 b548 (neg2 b21) (neg2 b508) (neg2 b58) b206 b242 b241 b276 (neg2 b74) b60 b10 b33 b59 b18 b476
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

theorem d15362 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ ¬ v 20 ∨ v 550 ∨ v 578 ∨ v 425 ∨ ¬ v 374 ∨ ¬ v 6 ∨ ¬ v 21 ∨ v 60 ∨ ¬ v 444 ∨ v 70 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b425 : ¬ v 425 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b417 : ¬ v 417 := u2x0 h.g25.c2203 (neg2 b275)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b68 : v 68 := u4x1 (d10402 v h) (neg2 b61) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b52 : ¬ v 52 := u4x2 h.g4.c411 (neg2 b20) (neg2 b21) (neg2 b53)
  have b426 : ¬ v 426 := u2x0 h.g25.c2229 b52
  have b8 : v 8 := u5x2 (d9908 v h) b60 (neg2 b378) b426 b425
  have b19 : ¬ v 19 := u4x2 h.g2.c182 (neg2 b6) (neg2 b8) (neg2 b20)
  have b17 : v 17 := u8x1 (d11293 v h) b19 (neg2 b374) b69 b550 b578 (neg2 b444) b70
  have b3 : ¬ v 3 := u4x0 h.g2.c171 (neg2 b8) (neg2 b17) (neg2 b20)
  have b49 : ¬ v 49 := u4x2 h.g4.c396 (neg2 b17) (neg2 b21) (neg2 b53)
  have b418 : v 418 := u4x2 (d9728 v h) b60 b3 b417
  exact u2x2 h.g25.c2207 (neg2 b418) b49

theorem d15363 (v : Nat → Prop) (h : Inputs v) : ¬ v 329 ∨ ¬ v 293 ∨ ¬ v 374 ∨ ¬ v 6 ∨ v 576 ∨ v 548 ∨ ¬ v 21 ∨ ¬ v 444 ∨ v 10 ∨ v 18 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b68 : v 68 := u4x1 (d10402 v h) (neg2 b61) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b547 : ¬ v 547 := u3x0 h.g31.c2753 (neg2 b376) b18
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b550 : ¬ v 550 := u3x0 h.g32.c2778 (neg2 b329) b18
  have b20 : v 20 := u8x7 (d11670 v h) (neg2 b293) b550 b578 b576 b548 (neg2 b75) (neg2 b378)
  have b53 : ¬ v 53 := u12x0 (d15362 v h) (neg2 b20) b550 b578 b425 (neg2 b374) (neg2 b6) (neg2 b21) b60 (neg2 b444) b70 b69
  have b430 : ¬ v 430 := u2x0 h.g25.c2240 b53
  have b429 : v 429 := u5x4 (d9912 v h) b60 (neg2 b379) b10 b430
  have b281 : v 281 := u2x1 h.g25.c2235 (neg2 b429)
  have b93 : ¬ v 93 := u6x5 (d10200 v h) (neg2 b281) b18 b576 b578 b575
  have b86 : ¬ v 86 := u6x2 (d10147 v h) (neg2 b281) b18 b548 b547 b550
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  exact u6x6 (d10515 v h) b69 b70 b172 b173 (neg2 b444) (neg2 b374)

theorem d15364 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 4 ∨ v 10 ∨ v 33 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b444 : v 444 := u7x0 (d15324 v h) b4 b10 b33 b18 b69 b476
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b68 : v 68 := u4x1 (d10402 v h) (neg2 b61) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b547 : ¬ v 547 := u3x0 h.g31.c2753 (neg2 b376) b18
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b276 : ¬ v 276 := u2x0 h.g14.c1292 (neg2 b61)
  have b74 : v 74 := u2x0 h.g11.c1006 (neg2 b61)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  have b548 : ¬ v 548 := u3x0 (d15331 v h) (neg2 b508) (neg2 b444)
  have b576 : ¬ v 576 := u3x0 (d15334 v h) (neg2 b508) (neg2 b444)
  have b612 : ¬ v 612 := u3x0 (d15348 v h) (neg2 b508) (neg2 b444)
  have b6 : v 6 := u8x0 (d15356 v h) (neg2 b508) b4 b10 b33 b18 b69 b476
  have b375 : ¬ v 375 := u8x0 (d15360 v h) (neg2 b508) b4 b10 b33 b18 b69 b476
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b417 : ¬ v 417 := u2x0 h.g25.c2203 (neg2 b275)
  have b477 : v 477 := u10x0 (d15361 v h) (neg2 b275) (neg2 b6) (neg2 b508) (neg2 b444) b10 b33 b18 b69 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b7 : v 7 := u3x2 h.g23.c2059 (neg2 b374) (neg2 b293)
  have b329 : ¬ v 329 := u11x0 (d15363 v h) (neg2 b293) (neg2 b374) (neg2 b6) b576 b548 (neg2 b21) (neg2 b444) b10 b18 b69
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b418 : ¬ v 418 := u2x0 h.g25.c2205 b329
  have b426 : ¬ v 426 := u2x0 h.g25.c2227 b329
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b3 : v 3 := u4x1 (d9728 v h) b60 b418 b417
  have b8 : v 8 := u5x2 (d9908 v h) b60 (neg2 b378) b426 b425
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b311 : ¬ v 311 := u5x0 (d15257 v h) (neg2 b7) (neg2 b8) (neg2 b413) (neg2 b374)
  have b27 : ¬ v 27 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b25)
  have b1 : ¬ v 1 := u4x0 h.g0.c3 (neg2 b7) (neg2 b3) (neg2 b8)
  have b28 : ¬ v 28 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b25)
  have b207 : ¬ v 207 := u3x0 (d9049 v h) b27 (neg2 b74)
  have b580 : ¬ v 580 := u3x0 h.g35.c3101 (neg2 b61) b27
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b208 : v 208 := u6x3 (d10511 v h) b476 b475 (neg2 b508) b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b243 : ¬ v 243 := u5x2 (d10494 v h) b476 b475 (neg2 b508) (neg2 b208)
  have b173 : ¬ v 173 := u3x0 h.g10.c908 (neg2 b94) b27
  have b582 : v 582 := u5x1 (d10207 v h) b311 b579 (neg2 b94) b580
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b172 : v 172 := u6x2 (d10515 v h) b69 b70 b173 (neg2 b444) (neg2 b374)
  have b341 : ¬ v 341 := u3x1 h.g35.c3118 (neg2 b582) b28
  have b614 : v 614 := u5x2 (d10274 v h) (neg2 b275) b33 b612 (neg2 b102)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b490 : ¬ v 490 := u2x0 h.g28.c2479 b341
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b550 : v 550 := u6x5 (d10147 v h) (neg2 b281) b18 (neg2 b86) b548 b547
  have b489 : v 489 := u5x4 (d9957 v h) (neg2 b61) (neg2 b377) b490 b27
  have b24 : v 24 := u3x2 h.g32.c2783 (neg2 b550) (neg2 b365)
  have b32 : v 32 := u3x2 h.g35.c3121 (neg2 b582) (neg2 b365)
  have b43 : v 43 := u2x1 h.g28.c2478 (neg2 b489)
  have b17 : ¬ v 17 := u4x0 h.g3.c315 (neg2 b24) (neg2 b25) (neg2 b32)
  have b44 : ¬ v 44 := u4x3 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b43)
  exact u13x13 (d15339 v h) (neg2 b208) b277 b17 b44 (neg2 b86) (neg2 b275) (neg2 b508) b475 b242 b241 b276 b33 b476

theorem d15365 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ ¬ v 7 ∨ ¬ v 8 ∨ v 477 ∨ v 526 ∨ v 518 ∨ ¬ v 329 ∨ ¬ v 3 ∨ ¬ v 323 ∨ ¬ v 2 ∨ v 475 ∨ ¬ v 378 ∨ ¬ v 376 ∨ v 33 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b526 : ¬ v 526 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b518 : ¬ v 518 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b514 : ¬ v 514 := u2x0 h.g29.c2584 (neg2 b323)
  have b513 : v 513 := u4x1 (d9770 v h) b63 b514 b33
  have b41 : v 41 := u2x1 h.g29.c2582 (neg2 b513)
  have b42 : ¬ v 42 := u7x3 (d15322 v h) b477 (neg2 b323) (neg2 b41) (neg2 b329) b475 b476
  have b44 : ¬ v 44 := u4x3 h.g3.c255 (neg2 b3) (neg2 b8) (neg2 b41)
  have b517 : ¬ v 517 := u2x0 h.g29.c2593 b42
  have b525 : ¬ v 525 := u2x0 h.g30.c2615 b44
  have b34 : v 34 := u5x2 (d9976 v h) b63 (neg2 b376) b517 b518
  have b36 : v 36 := u5x2 (d9984 v h) b63 (neg2 b378) b526 b525
  exact u4x4 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b34) (neg2 b36)

theorem d15366 (v : Nat → Prop) (h : Inputs v) : ¬ v 86 ∨ v 592 ∨ v 584 ∨ v 580 ∨ v 23 ∨ v 548 ∨ v 582 ∨ v 325 ∨ ¬ v 8 ∨ v 477 ∨ v 550 ∨ ¬ v 3 ∨ ¬ v 509 ∨ ¬ v 323 ∨ v 591 ∨ v 579 ∨ v 475 ∨ v 547 ∨ v 324 ∨ ¬ v 75 ∨ v 33 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b592 : ¬ v 592 := fun z => rejected (Or.inr (Or.inl z))
  have b584 : ¬ v 584 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b582 : ¬ v 582 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b325 : ¬ v 325 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b591 : ¬ v 591 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b324 : ¬ v 324 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b311 : ¬ v 311 := u6x1 (d10144 v h) b23 (neg2 b86) b548 b547 b550
  have b97 : ¬ v 97 := u4x1 (d10231 v h) b311 b592 b591
  have b94 : ¬ v 94 := u5x3 (d10207 v h) b311 b582 b579 b580
  have b327 : ¬ v 327 := u2x0 h.g19.c1691 b97
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b17 : v 17 := u14x4 (d15349 v h) (neg2 b86) b327 b23 b325 (neg2 b323) b584 b550 b548 b547 b242 b241 b324 b33
  have b207 : v 207 := u7x5 (d10375 v h) b477 b476 b475 (neg2 b509) b208 b206
  have b20 : ¬ v 20 := u4x3 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b17)
  exact u3x3 (d12793 v h) (neg2 b207) b20 (neg2 b75)

theorem d15367 (v : Nat → Prop) (h : Inputs v) : v 23 ∨ v 604 ∨ v 548 ∨ v 576 ∨ v 582 ∨ v 325 ∨ ¬ v 7 ∨ ¬ v 8 ∨ v 5 ∨ v 477 ∨ v 550 ∨ v 578 ∨ v 606 ∨ ¬ v 3 ∨ ¬ v 509 ∨ ¬ v 323 ∨ v 6 ∨ v 591 ∨ v 579 ∨ v 475 ∨ v 603 ∨ v 547 ∨ v 575 ∨ ¬ v 444 ∨ v 33 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : ¬ v 23 := fun z => rejected (Or.inl z)
  have b604 : ¬ v 604 := fun z => rejected (Or.inr (Or.inl z))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b582 : ¬ v 582 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b325 : ¬ v 325 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b606 : ¬ v 606 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b591 : ¬ v 591 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b603 : ¬ v 603 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))))
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b324 : ¬ v 324 := u2x0 h.g19.c1664 (neg2 b61)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b72 : v 72 := u2x0 h.g8.c730 (neg2 b61)
  have b57 : v 57 := u2x0 h.g7.c592 (neg2 b61)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b65 : ¬ v 65 := u3x1 h.g26.c2306 (neg2 b444) b23
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b584 : ¬ v 584 := u2x0 h.g36.c3138 b65
  have b592 : ¬ v 592 := u2x0 h.g36.c3221 b65
  have b86 : ¬ v 86 := u22x0 (d15366 v h) b592 b584 b580 b23 b548 b582 b325 (neg2 b8) b477 b550 (neg2 b3) (neg2 b509) (neg2 b323) b591 b579 b475 b547 b324 (neg2 b75) b33 b476
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b100 : v 100 := u10x6 (d14777 v h) b79 (neg2 b57) (neg2 b72) b5 (neg2 b7) (neg2 b8) b182 b6 b177
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b311 : ¬ v 311 := u6x1 (d10256 v h) b23 (neg2 b100) b604 b603 b606
  exact u5x5 (d10199 v h) b311 b576 b578 b575 (neg2 b93)

theorem d15368 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ ¬ v 509 ∨ ¬ v 375 ∨ v 6 ∨ ¬ v 2 ∨ ¬ v 58 ∨ ¬ v 444 ∨ v 10 ∨ v 33 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b429 : ¬ v 429 := u2x0 h.g25.c2236 (neg2 b299)
  have b430 : v 430 := u5x3 (d9912 v h) b60 (neg2 b379) b10 b429
  have b329 : v 329 := u2x1 h.g25.c2238 (neg2 b430)
  have b550 : ¬ v 550 := u3x0 h.g32.c2778 (neg2 b329) b18
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b606 : ¬ v 606 := u3x0 h.g38.c3372 (neg2 b329) b18
  have b347 : ¬ v 347 := u2x1 h.g25.c2239 (neg2 b430)
  have b526 : ¬ v 526 := u2x0 h.g30.c2616 b347
  have b518 : ¬ v 518 := u2x0 h.g30.c2594 b347
  have b53 : v 53 := u2x1 h.g25.c2240 (neg2 b430)
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b413 : ¬ v 413 := u3x0 h.g24.c2186 (neg2 b299) b10
  have b3 : v 3 := u4x0 (d10605 v h) b413 b60 (neg2 b323)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b405 : ¬ v 405 := u2x0 h.g24.c2131 b275
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b591 : ¬ v 591 := u2x0 h.g36.c3207 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b603 : ¬ v 603 := u3x0 h.g38.c3347 (neg2 b376) b18
  have b547 : ¬ v 547 := u3x0 h.g31.c2753 (neg2 b376) b18
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b5 : ¬ v 5 := u8x2 (d15271 v h) (neg2 b414) b477 (neg2 b3) (neg2 b2) b475 b10 b476
  have b26 : v 26 := u5x0 (d10361 v h) (neg2 b329) b477 b476 b475
  have b8 : v 8 := u3x2 h.g25.c2193 (neg2 b414) (neg2 b341)
  have b7 : v 7 := u3x2 h.g23.c2067 (neg2 b375) (neg2 b341)
  have b1 : ¬ v 1 := u4x0 h.g0.c57 (neg2 b2) (neg2 b25) (neg2 b26)
  have b390 : v 390 := u5x2 (d9716 v h) b59 (neg2 b377) b5 b389
  have b28 : ¬ v 28 := u4x3 h.g0.c65 (neg2 b2) (neg2 b7) (neg2 b26)
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b51 : v 51 := u2x1 h.g23.c2092 (neg2 b390)
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  have b63 : v 63 := u15x0 (d15365 v h) (neg2 b7) (neg2 b8) b477 b526 b518 (neg2 b329) (neg2 b3) (neg2 b323) (neg2 b2) b475 (neg2 b378) (neg2 b376) b33 b476
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  have b19 : ¬ v 19 := u4x0 h.g4.c407 (neg2 b21) (neg2 b51) (neg2 b53)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b548 : ¬ v 548 := u3x0 h.g32.c2763 (neg2 b61) b19
  have b604 : ¬ v 604 := u3x0 h.g38.c3357 (neg2 b61) b19
  have b23 : v 23 := u26x0 (d15367 v h) b604 b548 b576 b582 b325 (neg2 b7) (neg2 b8) b5 b477 b550 b578 b606 (neg2 b3) (neg2 b509) (neg2 b323) b6 b591 b579 b475 b603 b547 b575 (neg2 b444) b33 b476
  have b281 : ¬ v 281 := u7x1 (d15336 v h) (neg2 b329) b6 b576 b548 (neg2 b376) b18
  have b55 : ¬ v 55 := u4x3 h.g5.c416 (neg2 b21) (neg2 b23) (neg2 b53)
  have b437 : ¬ v 437 := u2x0 h.g25.c2257 b281
  exact u8x8 (d15250 v h) b55 b405 (neg2 b8) (neg2 b7) b437 b60 (neg2 b381) b59

theorem d15369 (v : Nat → Prop) (h : Inputs v) : ¬ v 93 ∨ v 21 ∨ ¬ v 477 ∨ v 578 ∨ v 614 ∨ ¬ v 509 ∨ v 575 ∨ ¬ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b576 : v 576 := u6x2 (d10206 v h) b21 (neg2 b299) b578 b575 (neg2 b93)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b19 : v 19 := u3x2 h.g35.c3060 (neg2 b576) (neg2 b61)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b23 : v 23 := u3x2 h.g26.c2306 (neg2 b444) (neg2 b65)
  have b612 : v 612 := u5x1 (d12729 v h) b614 (neg2 b477) (neg2 b509) (neg2 b102)
  have b35 : v 35 := u3x2 h.g39.c3439 (neg2 b612) (neg2 b61)
  have b39 : v 39 := u3x2 h.g39.c3443 (neg2 b612) (neg2 b65)
  exact u4x4 h.g4.c353 (neg2 b19) (neg2 b23) (neg2 b35) (neg2 b39)

theorem d15370 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ ¬ v 8 ∨ ¬ v 64 ∨ ¬ v 41 ∨ ¬ v 36 ∨ v 530 ∨ ¬ v 3 ∨ ¬ v 380 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b530 : ¬ v 530 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b380 : v 380 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b38 : ¬ v 38 := u4x3 h.g3.c244 (neg2 b8) (neg2 b12) (neg2 b36)
  have b46 : ¬ v 46 := u4x3 h.g3.c257 (neg2 b3) (neg2 b12) (neg2 b41)
  have b529 : v 529 := u5x3 (d9989 v h) (neg2 b64) (neg2 b380) b38 b530
  exact u2x2 h.g30.c2626 (neg2 b529) b46

theorem d15371 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 64 ∨ v 183 ∨ ¬ v 41 ∨ v 63 ∨ ¬ v 36 ∨ v 538 ∨ v 530 ∨ ¬ v 3 ∨ v 6 ∨ ¬ v 382 ∨ ¬ v 380 ∨ ¬ v 72 ∨ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b183 : ¬ v 183 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b538 : ¬ v 538 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b530 : ¬ v 530 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b380 : v 380 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b12 : ¬ v 12 := u8x0 (d15370 v h) (neg2 b8) (neg2 b64) (neg2 b41) (neg2 b36) b530 (neg2 b3) (neg2 b380)
  have b182 : ¬ v 182 := u2x0 h.g10.c939 b12
  have b184 : v 184 := u6x2 (d9836 v h) b79 (neg2 b72) b183 b182 b6
  have b16 : v 16 := u2x1 h.g11.c945 (neg2 b184)
  have b40 : ¬ v 40 := u4x3 h.g3.c246 (neg2 b8) (neg2 b16) (neg2 b36)
  have b48 : ¬ v 48 := u4x3 h.g3.c259 (neg2 b3) (neg2 b16) (neg2 b41)
  have b537 : v 537 := u5x4 (d9996 v h) b63 (neg2 b382) b40 b538
  exact u2x2 h.g30.c2648 (neg2 b537) b48

theorem d15372 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 37 ∨ ¬ v 299 ∨ v 614 ∨ v 586 ∨ ¬ v 61 ∨ v 583 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inl z))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b586 : ¬ v 586 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b584 : ¬ v 584 := u3x0 h.g36.c3142 (neg2 b61) b35
  have b102 : ¬ v 102 := u5x4 (d10275 v h) b37 (neg2 b299) b614 b612
  have b95 : ¬ v 95 := u6x3 (d10219 v h) b37 (neg2 b299) b586 b584 b583
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  exact u2x2 h.g13.c1181 (neg2 b243) b95

theorem d15373 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 36 ∨ v 425 ∨ ¬ v 53 ∨ v 389 ∨ v 614 ∨ v 586 ∨ ¬ v 509 ∨ v 6 ∨ ¬ v 2 ∨ ¬ v 378 ∨ ¬ v 377 ∨ v 60 ∨ ¬ v 61 ∨ v 583 ∨ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b425 : ¬ v 425 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b389 : ¬ v 389 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b586 : ¬ v 586 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b37 : ¬ v 37 := u4x1 h.g6.c551 (neg2 b36) (neg2 b52) (neg2 b53)
  have b35 : v 35 := u7x0 (d15372 v h) b37 (neg2 b299) b614 b586 (neg2 b61) b583
  have b281 : v 281 := u8x0 (d14895 v h) (neg2 b377) (neg2 b35) (neg2 b378) b6 (neg2 b36) b8 b60
  have b51 : ¬ v 51 := u4x2 h.g6.c546 (neg2 b35) (neg2 b36) (neg2 b52)
  have b34 : v 34 := u3x2 h.g29.c2562 (neg2 b509) (neg2 b281)
  have b390 : ¬ v 390 := u2x0 h.g23.c2092 b51
  have b5 : ¬ v 5 := u4x1 h.g1.c92 (neg2 b2) (neg2 b34) (neg2 b35)
  exact u5x5 (d9716 v h) b59 (neg2 b377) b390 b5 b389

theorem d15374 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ ¬ v 8 ∨ ¬ v 477 ∨ v 550 ∨ v 578 ∨ v 538 ∨ v 530 ∨ ¬ v 3 ∨ v 614 ∨ ¬ v 509 ∨ v 514 ∨ v 6 ∨ ¬ v 382 ∨ ¬ v 380 ∨ v 547 ∨ v 575 ∨ ¬ v 444 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b538 : ¬ v 538 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b530 : ¬ v 530 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b514 : ¬ v 514 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b380 : v 380 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b36 : v 36 := u3x2 h.g29.c2564 (neg2 b509) (neg2 b293)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b72 : v 72 := u2x0 h.g8.c730 (neg2 b61)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b93 : ¬ v 93 := u8x0 (d15369 v h) b21 (neg2 b477) b578 b614 (neg2 b509) b575 (neg2 b444)
  have b513 : v 513 := u4x1 (d9770 v h) b63 b514 b33
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b183 : ¬ v 183 := u2x0 h.g10.c940 b93
  have b41 : v 41 := u2x1 h.g29.c2582 (neg2 b513)
  have b172 : v 172 := u3x1 (d10332 v h) b6 b173
  have b64 : ¬ v 64 := u14x1 (d15371 v h) (neg2 b8) b183 (neg2 b41) b63 (neg2 b36) b538 b530 (neg2 b3) b6 (neg2 b382) (neg2 b380) (neg2 b72) b79
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b548 : ¬ v 548 := u2x0 h.g32.c2759 b64
  exact u6x6 (d10150 v h) b21 (neg2 b299) (neg2 b86) b548 b547 b550

theorem d15375 (v : Nat → Prop) (h : Inputs v) : v 37 ∨ ¬ v 63 ∨ ¬ v 299 ∨ v 614 ∨ v 586 ∨ ¬ v 75 ∨ v 583 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : ¬ v 37 := fun z => rejected (Or.inl z)
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b586 : ¬ v 586 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b584 : ¬ v 584 := u3x0 h.g36.c3144 (neg2 b63) b37
  have b612 : ¬ v 612 := u3x0 h.g39.c3441 (neg2 b63) b37
  have b95 : ¬ v 95 := u6x3 (d10219 v h) b37 (neg2 b299) b586 b584 b583
  have b102 : ¬ v 102 := u5x4 (d10275 v h) b37 (neg2 b299) b614 b612
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  exact u4x4 (d10000 v h) b102 b243 b242 b241

theorem d15376 (v : Nat → Prop) (h : Inputs v) : v 548 ∨ v 20 ∨ ¬ v 37 ∨ ¬ v 21 ∨ ¬ v 293 ∨ v 550 ∨ v 578 ∨ ¬ v 378 ∨ v 547 ∨ ¬ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b548 : ¬ v 548 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b576 : v 576 := u8x3 (d11670 v h) (neg2 b293) b550 b578 b548 (neg2 b75) (neg2 b378) b20
  have b86 : ¬ v 86 := u6x2 (d10146 v h) (neg2 b293) b20 b548 b547 b550
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  exact u6x6 (d8223 v h) (neg2 b576) b172 b192 (neg2 b444) (neg2 b21) (neg2 b37)

theorem d15377 (v : Nat → Prop) (h : Inputs v) : ¬ v 37 ∨ ¬ v 21 ∨ ¬ v 293 ∨ v 550 ∨ v 578 ∨ ¬ v 53 ∨ v 393 ∨ ¬ v 509 ∨ v 6 ∨ ¬ v 2 ∨ ¬ v 378 ∨ ¬ v 377 ∨ v 547 ∨ ¬ v 444 ∨ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b393 : ¬ v 393 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b36 : v 36 := u3x2 h.g29.c2564 (neg2 b509) (neg2 b293)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b20 : ¬ v 20 := u4x0 h.g4.c355 (neg2 b21) (neg2 b36) (neg2 b37)
  have b52 : ¬ v 52 := u4x2 h.g6.c551 (neg2 b36) (neg2 b37) (neg2 b53)
  have b394 : ¬ v 394 := u2x0 h.g23.c2103 b52
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b548 : v 548 := u10x0 (d15376 v h) b20 (neg2 b37) (neg2 b21) (neg2 b293) b550 b578 (neg2 b378) b547 (neg2 b444)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b19 : v 19 := u3x2 h.g32.c2763 (neg2 b548) (neg2 b61)
  have b281 : ¬ v 281 := u3x1 h.g29.c2562 (neg2 b509) b34
  have b51 : ¬ v 51 := u4x2 h.g4.c407 (neg2 b19) (neg2 b21) (neg2 b53)
  have b421 : ¬ v 421 := u2x0 h.g25.c2213 b281
  have b422 : ¬ v 422 := u2x0 h.g25.c2218 b51
  exact u5x5 (d9905 v h) (neg2 b61) (neg2 b377) b6 b422 b421

theorem d15378 (v : Nat → Prop) (h : Inputs v) : v 281 ∨ v 548 ∨ v 44 ∨ v 63 ∨ ¬ v 35 ∨ ¬ v 21 ∨ ¬ v 8 ∨ ¬ v 36 ∨ ¬ v 477 ∨ v 301 ∨ v 550 ∨ v 578 ∨ v 405 ∨ v 393 ∨ ¬ v 299 ∨ ¬ v 375 ∨ v 6 ∨ v 575 ∨ ¬ v 58 ∨ v 60 ∨ ¬ v 444 ∨ v 10 ∨ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b281 : ¬ v 281 := fun z => rejected (Or.inl z)
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inl z))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b301 : ¬ v 301 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b405 : ¬ v 405 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b393 : ¬ v 393 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))
  have b29 : v 29 := u3x2 h.g28.c2438 (neg2 b477) (neg2 b299)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b429 : ¬ v 429 := u2x0 h.g25.c2236 (neg2 b299)
  have b430 : v 430 := u5x3 (d9912 v h) b60 (neg2 b379) b10 b429
  have b347 : ¬ v 347 := u2x1 h.g25.c2239 (neg2 b430)
  have b534 : ¬ v 534 := u2x0 h.g30.c2638 b347
  have b53 : v 53 := u2x1 h.g25.c2240 (neg2 b430)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b413 : ¬ v 413 := u3x0 h.g24.c2186 (neg2 b299) b10
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b587 : ¬ v 587 := u2x0 h.g36.c3165 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b300 : ¬ v 300 := u2x0 h.g17.c1472 (neg2 b61)
  have b74 : v 74 := u2x0 h.g11.c1006 (neg2 b61)
  have b421 : ¬ v 421 := u2x0 h.g25.c2213 b281
  have b437 : ¬ v 437 := u2x0 h.g25.c2257 b281
  have b27 : ¬ v 27 := u7x2 (d14989 v h) b281 (neg2 b58) b6 (neg2 b29) b10 b60
  have b422 : v 422 := u5x3 (d9905 v h) (neg2 b61) (neg2 b377) b6 b421
  have b207 : ¬ v 207 := u3x0 (d9049 v h) b27 (neg2 b74)
  have b580 : ¬ v 580 := u3x0 h.g35.c3101 (neg2 b61) b27
  have b51 : v 51 := u2x1 h.g25.c2218 (neg2 b422)
  have b19 : ¬ v 19 := u4x0 h.g4.c407 (neg2 b21) (neg2 b51) (neg2 b53)
  have b52 : ¬ v 52 := u4x3 h.g6.c546 (neg2 b35) (neg2 b36) (neg2 b51)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b394 : ¬ v 394 := u2x0 h.g23.c2103 b52
  have b20 : v 20 := u8x7 (d11670 v h) (neg2 b293) b550 b578 b576 b548 (neg2 b75) (neg2 b378)
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b359 : ¬ v 359 := u5x0 (d15254 v h) (neg2 b8) (neg2 b7) (neg2 b414) (neg2 b375)
  have b55 : v 55 := u8x0 (d15250 v h) b405 (neg2 b8) (neg2 b7) b437 b60 (neg2 b381) b59
  have b582 : ¬ v 582 := u2x0 h.g35.c3114 b359
  have b23 : ¬ v 23 := u4x1 h.g5.c416 (neg2 b21) (neg2 b53) (neg2 b55)
  have b31 : ¬ v 31 := u4x1 h.g6.c500 (neg2 b29) (neg2 b53) (neg2 b55)
  have b39 : ¬ v 39 := u4x1 h.g6.c549 (neg2 b35) (neg2 b51) (neg2 b55)
  have b94 : ¬ v 94 := u6x4 (d10208 v h) b28 (neg2 b293) b582 b579 b580
  have b65 : ¬ v 65 := u3x1 h.g26.c2306 (neg2 b444) b23
  have b311 : ¬ v 311 := u3x1 h.g28.c2440 (neg2 b477) b31
  have b533 : v 533 := u5x4 (d9992 v h) b63 (neg2 b381) b39 b534
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b588 : ¬ v 588 := u2x0 h.g36.c3179 b65
  have b93 : ¬ v 93 := u5x4 (d10199 v h) b311 b576 b578 b575
  have b47 : v 47 := u2x1 h.g30.c2637 (neg2 b533)
  have b103 : ¬ v 103 := u5x1 (d10314 v h) b44 b208 b207 b206
  have b96 : ¬ v 96 := u4x1 (d10223 v h) b359 b587 b588
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b43 : ¬ v 43 := u4x0 h.g6.c577 (neg2 b47) (neg2 b51) (neg2 b55)
  have b304 : ¬ v 304 := u2x0 h.g17.c1506 b103
  have b303 : ¬ v 303 := u2x0 h.g17.c1499 b96
  have b172 : v 172 := u3x1 (d10332 v h) b6 b173
  have b89 : ¬ v 89 := u3x1 h.g10.c903 (neg2 b172) b43
  exact u6x6 (d10035 v h) b89 (neg2 b299) b301 b300 b303 b304

theorem d15379 (v : Nat → Prop) (h : Inputs v) : v 548 ∨ v 44 ∨ v 63 ∨ ¬ v 35 ∨ ¬ v 21 ∨ ¬ v 8 ∨ ¬ v 477 ∨ v 301 ∨ v 405 ∨ v 393 ∨ v 389 ∨ ¬ v 509 ∨ ¬ v 375 ∨ v 6 ∨ ¬ v 2 ∨ ¬ v 58 ∨ ¬ v 444 ∨ v 10 ∨ v 59 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b548 : ¬ v 548 := fun z => rejected (Or.inl z)
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b301 : ¬ v 301 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b405 : ¬ v 405 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b393 : ¬ v 393 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b389 : ¬ v 389 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b36 : v 36 := u3x2 h.g29.c2564 (neg2 b509) (neg2 b293)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b429 : ¬ v 429 := u2x0 h.g25.c2236 (neg2 b299)
  have b430 : v 430 := u5x3 (d9912 v h) b60 (neg2 b379) b10 b429
  have b329 : v 329 := u2x1 h.g25.c2238 (neg2 b430)
  have b550 : ¬ v 550 := u3x0 h.g32.c2778 (neg2 b329) b18
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b53 : v 53 := u2x1 h.g25.c2240 (neg2 b430)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b281 : v 281 := u23x0 (d15378 v h) b548 b44 b63 (neg2 b35) (neg2 b21) (neg2 b8) (neg2 b36) (neg2 b477) b301 b550 b578 b405 b393 (neg2 b299) (neg2 b375) b6 b575 (neg2 b58) b60 (neg2 b444) b10 b59
  have b576 : v 576 := u7x3 (d15336 v h) (neg2 b329) (neg2 b281) b6 b548 (neg2 b376) b18
  have b34 : v 34 := u3x2 h.g29.c2562 (neg2 b509) (neg2 b281)
  have b19 : v 19 := u3x2 h.g35.c3060 (neg2 b576) (neg2 b61)
  have b5 : ¬ v 5 := u4x1 h.g1.c92 (neg2 b2) (neg2 b34) (neg2 b35)
  have b51 : ¬ v 51 := u4x2 h.g4.c407 (neg2 b19) (neg2 b21) (neg2 b53)
  have b390 : v 390 := u5x2 (d9716 v h) b59 (neg2 b377) b5 b389
  exact u2x2 h.g23.c2092 (neg2 b390) b51

theorem d15380 (v : Nat → Prop) (h : Inputs v) : ¬ v 375 ∨ v 6 ∨ v 508 ∨ ¬ v 58 ∨ ¬ v 444 ∨ v 4 ∨ v 10 ∨ v 33 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b544 : ¬ v 544 := u3x0 h.g31.c2722 (neg2 b61) b6
  have b572 : ¬ v 572 := u3x0 h.g34.c3019 (neg2 b61) b6
  have b600 : ¬ v 600 := u3x0 h.g37.c3316 (neg2 b61) b6
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b2 : v 2 := u7x0 (d15182 v h) b508 (neg2 b379) b60 b10 b33 b373
  have b382 : v 382 := u2x0 h.g37.c3248 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b599 : ¬ v 599 := u3x0 h.g37.c3306 (neg2 b376) b4
  have b571 : ¬ v 571 := u3x0 h.g34.c3009 (neg2 b376) b4
  have b543 : ¬ v 543 := u3x0 h.g31.c2712 (neg2 b376) b4
  have b547 : ¬ v 547 := u3x0 h.g31.c2753 (neg2 b376) b18
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b583 : ¬ v 583 := u2x0 (d8439 v h) b33
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b514 : ¬ v 514 := u2x0 h.g29.c2584 (neg2 b323)
  have b509 : v 509 := u4x2 (d10463 v h) (neg2 b323) b33 b508
  have b586 : ¬ v 586 := u3x0 h.g36.c3156 (neg2 b323) b33
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b429 : ¬ v 429 := u2x0 h.g25.c2236 (neg2 b299)
  have b413 : ¬ v 413 := u3x0 h.g24.c2186 (neg2 b299) b10
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b405 : ¬ v 405 := u2x0 h.g24.c2131 b275
  have b430 : v 430 := u5x3 (d9912 v h) b60 (neg2 b379) b10 b429
  have b3 : v 3 := u4x0 (d10605 v h) b413 b60 (neg2 b323)
  have b347 : ¬ v 347 := u2x1 h.g25.c2239 (neg2 b430)
  have b329 : v 329 := u2x1 h.g25.c2238 (neg2 b430)
  have b53 : v 53 := u2x1 h.g25.c2240 (neg2 b430)
  have b530 : ¬ v 530 := u2x0 h.g30.c2627 b347
  have b538 : ¬ v 538 := u2x0 h.g30.c2649 b347
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b550 : ¬ v 550 := u3x0 h.g32.c2778 (neg2 b329) b18
  have b574 : ¬ v 574 := u3x0 h.g34.c3034 (neg2 b329) b4
  have b602 : ¬ v 602 := u3x0 h.g37.c3331 (neg2 b329) b4
  have b546 : ¬ v 546 := u3x0 h.g31.c2737 (neg2 b329) b4
  have b92 : ¬ v 92 := u6x5 (d10195 v h) b10 (neg2 b299) b574 b572 b571
  have b99 : ¬ v 99 := u6x4 (d10254 v h) b10 (neg2 b299) b602 b600 b599
  have b85 : ¬ v 85 := u6x5 (d10139 v h) b10 (neg2 b299) b546 b544 b543
  have b148 : ¬ v 148 := u2x0 h.g9.c802 b92
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b147 : ¬ v 147 := u2x0 h.g9.c799 b85
  have b78 : v 78 := u6x0 (d9812 v h) (neg2 b73) b149 b147 b148 b18
  have b301 : ¬ v 301 := u3x0 h.g17.c1487 (neg2 b78) b10
  have b477 : v 477 := u12x0 (d15368 v h) (neg2 b509) (neg2 b375) b6 (neg2 b2) (neg2 b58) (neg2 b444) b10 b33 b59 b18 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b29 : v 29 := u3x2 h.g28.c2438 (neg2 b477) (neg2 b299)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b36 : v 36 := u3x2 h.g29.c2564 (neg2 b509) (neg2 b293)
  have b8 : v 8 := u16x0 (d15373 v h) (neg2 b36) b425 (neg2 b53) b389 b614 b586 (neg2 b509) b6 (neg2 b2) (neg2 b378) (neg2 b377) b60 (neg2 b61) b583 b59
  have b21 : v 21 := u18x0 (d15374 v h) (neg2 b8) (neg2 b477) b550 b578 b538 b530 (neg2 b3) b614 (neg2 b509) b514 b6 (neg2 b382) (neg2 b380) b547 b575 (neg2 b444) b33
  have b37 : ¬ v 37 := u15x0 (d15377 v h) (neg2 b21) (neg2 b293) b550 b578 (neg2 b53) b393 (neg2 b509) b6 (neg2 b2) (neg2 b378) (neg2 b377) b547 (neg2 b444) b59
  have b35 : v 35 := u7x0 (d15372 v h) b37 (neg2 b299) b614 b586 (neg2 b61) b583
  have b63 : ¬ v 63 := u7x1 (d15375 v h) b37 (neg2 b299) b614 b586 (neg2 b75) b583
  have b513 : v 513 := u4x1 (d9770 v h) b63 b514 b33
  have b41 : v 41 := u2x1 h.g29.c2582 (neg2 b513)
  have b44 : ¬ v 44 := u4x3 h.g3.c255 (neg2 b3) (neg2 b8) (neg2 b41)
  have b548 : v 548 := u20x0 (d15379 v h) b44 b63 (neg2 b35) (neg2 b21) (neg2 b8) (neg2 b477) b301 b405 b393 b389 (neg2 b509) (neg2 b375) b6 (neg2 b2) (neg2 b58) (neg2 b444) b10 b59 b18
  have b19 : v 19 := u3x2 h.g32.c2763 (neg2 b548) (neg2 b61)
  have b51 : ¬ v 51 := u4x2 h.g4.c407 (neg2 b19) (neg2 b21) (neg2 b53)
  have b27 : ¬ v 27 := u4x2 h.g3.c323 (neg2 b19) (neg2 b21) (neg2 b29)
  have b390 : ¬ v 390 := u2x0 h.g23.c2092 b51
  have b5 : ¬ v 5 := u6x3 (d6855 v h) b10 b27 (neg2 b8) (neg2 b3) (neg2 b2)
  exact u5x5 (d9716 v h) b59 (neg2 b377) b390 b5 b389

theorem d15381 (v : Nat → Prop) (h : Inputs v) : ¬ v 93 ∨ v 578 ∨ v 21 ∨ v 614 ∨ ¬ v 281 ∨ ¬ v 275 ∨ ¬ v 444 ∨ v 33 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b576 : v 576 := u6x2 (d10200 v h) (neg2 b281) b18 b578 b575 (neg2 b93)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b19 : v 19 := u3x2 h.g35.c3060 (neg2 b576) (neg2 b61)
  have b612 : v 612 := u5x3 (d10274 v h) (neg2 b275) b33 b614 (neg2 b102)
  have b23 : v 23 := u3x2 h.g26.c2306 (neg2 b444) (neg2 b65)
  have b35 : v 35 := u3x2 h.g39.c3439 (neg2 b612) (neg2 b61)
  have b39 : v 39 := u3x2 h.g39.c3443 (neg2 b612) (neg2 b65)
  exact u4x4 h.g4.c353 (neg2 b19) (neg2 b23) (neg2 b35) (neg2 b39)

theorem d15382 (v : Nat → Prop) (h : Inputs v) : ¬ v 616 ∨ ¬ v 22 ∨ ¬ v 19 ∨ ¬ v 64 ∨ ¬ v 61 := by
  apply Classical.byContradiction
  intro rejected
  have b616 : v 616 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b43 : v 43 := u3x2 h.g39.c3480 (neg2 b616) (neg2 b61)
  have b46 : v 46 := u3x2 h.g39.c3483 (neg2 b616) (neg2 b64)
  exact u4x4 h.g4.c380 (neg2 b19) (neg2 b22) (neg2 b43) (neg2 b46)

theorem d15383 (v : Nat → Prop) (h : Inputs v) : ¬ v 329 ∨ v 616 ∨ v 588 ∨ ¬ v 86 ∨ ¬ v 29 ∨ v 477 ∨ v 283 ∨ ¬ v 45 ∨ ¬ v 281 ∨ v 587 ∨ v 475 ∨ v 615 ∨ v 282 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b616 : ¬ v 616 := fun z => rejected (Or.inr (Or.inl z))
  have b588 : ¬ v 588 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b587 : ¬ v 587 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b615 : ¬ v 615 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b282 : ¬ v 282 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b26 : v 26 := u5x0 (d10361 v h) (neg2 b329) b477 b476 b475
  have b42 : ¬ v 42 := u4x2 h.g5.c458 (neg2 b26) (neg2 b29) (neg2 b45)
  have b96 : ¬ v 96 := u5x2 (d10224 v h) b42 (neg2 b329) b587 b588
  have b103 : ¬ v 103 := u5x2 (d10285 v h) b42 (neg2 b329) b615 b616
  have b285 : ¬ v 285 := u2x0 h.g15.c1364 b96
  have b286 : ¬ v 286 := u2x0 h.g15.c1371 b103
  exact u7x7 (d10018 v h) (neg2 b86) b18 (neg2 b281) b286 b283 b282 b285

theorem d15384 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ ¬ v 36 ∨ v 614 ∨ v 477 ∨ v 283 ∨ ¬ v 78 ∨ v 529 ∨ ¬ v 3 ∨ ¬ v 45 ∨ ¬ v 281 ∨ v 414 ∨ v 402 ∨ ¬ v 347 ∨ ¬ v 275 ∨ v 6 ∨ ¬ v 2 ∨ v 587 ∨ v 579 ∨ v 475 ∨ ¬ v 377 ∨ v 615 ∨ ¬ v 380 ∨ ¬ v 444 ∨ v 33 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b529 : ¬ v 529 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b402 : ¬ v 402 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b587 : ¬ v 587 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b615 : ¬ v 615 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b380 : v 380 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))))
  have b29 : v 29 := u5x1 (d10362 v h) (neg2 b347) b477 b476 b475
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b513 : ¬ v 513 := u2x0 h.g29.c2581 (neg2 b275)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b547 : ¬ v 547 := u3x0 h.g31.c2753 (neg2 b376) b18
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b282 : ¬ v 282 := u2x0 h.g15.c1337 (neg2 b61)
  have b74 : v 74 := u2x0 h.g11.c1006 (neg2 b61)
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b578 : ¬ v 578 := u3x0 h.g35.c3078 (neg2 b347) b21
  have b550 : ¬ v 550 := u3x0 h.g32.c2781 (neg2 b347) b21
  have b514 : v 514 := u4x2 (d9770 v h) b63 b513 b33
  have b49 : v 49 := u2x1 h.g29.c2585 (neg2 b514)
  have b93 : ¬ v 93 := u9x0 (d15381 v h) b578 b21 b614 (neg2 b281) (neg2 b275) (neg2 b444) b33 b18
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b172 : v 172 := u3x1 (d10332 v h) b6 b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b548 : v 548 := u6x3 (d10147 v h) (neg2 b281) b18 (neg2 b86) b547 b550
  have b64 : v 64 := u2x1 h.g32.c2759 (neg2 b548)
  have b19 : v 19 := u3x2 h.g32.c2763 (neg2 b548) (neg2 b61)
  have b22 : v 22 := u3x2 h.g26.c2305 (neg2 b444) (neg2 b64)
  have b588 : ¬ v 588 := u5x0 (d11338 v h) (neg2 b19) (neg2 b22) (neg2 b61) (neg2 b64)
  have b616 : ¬ v 616 := u5x0 (d15382 v h) (neg2 b22) (neg2 b19) (neg2 b64) (neg2 b61)
  have b329 : ¬ v 329 := u15x0 (d15383 v h) b616 b588 (neg2 b86) (neg2 b29) b477 b283 (neg2 b45) (neg2 b281) b587 b475 b615 b282 b18 b476
  have b434 : ¬ v 434 := u2x0 h.g25.c2249 b329
  have b422 : ¬ v 422 := u2x0 h.g25.c2216 b329
  have b421 : v 421 := u5x4 (d9904 v h) b60 (neg2 b377) b6 b422
  have b43 : v 43 := u2x1 h.g25.c2215 (neg2 b421)
  have b27 : ¬ v 27 := u4x0 h.g5.c463 (neg2 b29) (neg2 b43) (neg2 b45)
  have b46 : ¬ v 46 := u4x3 h.g4.c380 (neg2 b19) (neg2 b22) (neg2 b43)
  have b207 : ¬ v 207 := u3x0 (d9049 v h) b27 (neg2 b74)
  have b580 : ¬ v 580 := u3x0 h.g35.c3101 (neg2 b61) b27
  have b608 : ¬ v 608 := u3x0 h.g38.c3398 (neg2 b61) b27
  have b401 : ¬ v 401 := u2x0 h.g24.c2122 b46
  have b433 : ¬ v 433 := u2x0 h.g25.c2248 b46
  have b497 : ¬ v 497 := u2x0 h.g28.c2500 b46
  have b11 : v 11 := u5x2 (d9722 v h) b59 (neg2 b380) b401 b402
  have b12 : v 12 := u5x2 (d9916 v h) b60 (neg2 b380) b434 b433
  have b54 : ¬ v 54 := u4x3 h.g3.c285 (neg2 b3) (neg2 b12) (neg2 b49)
  have b498 : ¬ v 498 := u2x0 h.g28.c2503 b54
  have b530 : ¬ v 530 := u2x0 h.g30.c2629 b54
  have b30 : v 30 := u5x2 (d9965 v h) (neg2 b64) (neg2 b380) b497 b498
  have b38 : v 38 := u5x2 (d9988 v h) b63 (neg2 b380) b529 b530
  have b26 : ¬ v 26 := u4x2 h.g0.c67 (neg2 b2) (neg2 b11) (neg2 b30)
  have b28 : ¬ v 28 := u4x0 h.g5.c440 (neg2 b30) (neg2 b36) (neg2 b38)
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  have b610 : ¬ v 610 := u3x0 h.g38.c3415 (neg2 b341) b28
  have b94 : ¬ v 94 := u6x4 (d10213 v h) (neg2 b281) b26 b582 b579 b580
  have b101 : ¬ v 101 := u6x5 (d4425 v h) (neg2 b78) b26 b608 b414 b610
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  exact u4x4 (d10309 v h) b101 b208 b207 b206

theorem d15388 (v : Nat → Prop) (h : Inputs v) : ¬ v 329 ∨ v 548 ∨ ¬ v 21 ∨ ¬ v 36 ∨ ¬ v 29 ∨ ¬ v 45 ∨ ¬ v 281 ∨ v 406 ∨ v 390 ∨ v 509 ∨ ¬ v 374 ∨ v 6 ∨ ¬ v 2 ∨ v 508 ∨ ¬ v 377 ∨ ¬ v 381 ∨ ¬ v 444 ∨ v 507 ∨ v 59 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b406 : ¬ v 406 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b390 : ¬ v 390 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b381 : v 381 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b34 : v 34 := u5x0 (d10126 v h) (neg2 b329) b509 b508 b507
  have b576 : v 576 := u7x3 (d15336 v h) (neg2 b329) (neg2 b281) b6 b548 (neg2 b376) b18
  have b7 : ¬ v 7 := u4x1 h.g1.c93 (neg2 b2) (neg2 b34) (neg2 b36)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b19 : v 19 := u3x2 h.g35.c3060 (neg2 b576) (neg2 b61)
  have b293 : ¬ v 293 := u3x1 h.g23.c2059 (neg2 b374) b7
  have b23 : v 23 := u3x2 h.g26.c2306 (neg2 b444) (neg2 b65)
  have b27 : ¬ v 27 := u4x2 h.g3.c323 (neg2 b19) (neg2 b21) (neg2 b29)
  have b43 : ¬ v 43 := u4x2 h.g4.c379 (neg2 b19) (neg2 b21) (neg2 b45)
  have b501 : ¬ v 501 := u2x0 h.g28.c2509 b293
  have b489 : ¬ v 489 := u2x0 h.g28.c2476 b293
  have b31 : ¬ v 31 := u4x3 h.g4.c332 (neg2 b21) (neg2 b23) (neg2 b29)
  have b47 : ¬ v 47 := u4x3 h.g4.c388 (neg2 b21) (neg2 b23) (neg2 b45)
  have b389 : ¬ v 389 := u2x0 h.g23.c2089 b43
  have b490 : v 490 := u5x2 (d9957 v h) (neg2 b61) (neg2 b377) b27 b489
  have b502 : v 502 := u5x2 (d9969 v h) (neg2 b65) (neg2 b381) b31 b501
  have b405 : ¬ v 405 := u2x0 h.g24.c2133 b47
  have b5 : v 5 := u5x3 (d9716 v h) b59 (neg2 b377) b390 b389
  have b51 : v 51 := u2x1 h.g28.c2481 (neg2 b490)
  have b55 : v 55 := u2x1 h.g29.c2514 (neg2 b502)
  have b13 : v 13 := u5x4 (d9724 v h) b59 (neg2 b381) b406 b405
  exact u4x4 h.g1.c157 (neg2 b5) (neg2 b13) (neg2 b51) (neg2 b55)

theorem d15389 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ v 608 ∨ v 207 ∨ v 576 ∨ v 27 ∨ ¬ v 21 ∨ ¬ v 29 ∨ v 477 ∨ ¬ v 78 ∨ ¬ v 45 ∨ ¬ v 281 ∨ v 414 ∨ v 406 ∨ ¬ v 2 ∨ v 475 ∨ ¬ v 381 ∨ v 575 ∨ v 206 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inl z))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b406 : ¬ v 406 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b381 : v 381 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b578 : v 578 := u6x3 (d10200 v h) (neg2 b281) b18 b576 b575 (neg2 b93)
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b20 : v 20 := u3x2 h.g35.c3077 (neg2 b578) (neg2 b341)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b31 : v 31 := u5x1 (d10364 v h) (neg2 b359) b477 b476 b475
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b47 : ¬ v 47 := u4x3 h.g5.c472 (neg2 b29) (neg2 b31) (neg2 b45)
  have b610 : ¬ v 610 := u3x0 h.g38.c3415 (neg2 b341) b28
  have b405 : ¬ v 405 := u2x0 h.g24.c2133 b47
  have b26 : v 26 := u6x1 (d4425 v h) (neg2 b78) b608 b414 b610 (neg2 b101)
  have b13 : v 13 := u5x4 (d9724 v h) b59 (neg2 b381) b406 b405
  exact u4x4 h.g0.c68 (neg2 b2) (neg2 b13) (neg2 b26) (neg2 b31)

theorem d15390 (v : Nat → Prop) (h : Inputs v) : ¬ v 550 ∨ ¬ v 21 ∨ v 477 ∨ ¬ v 45 ∨ v 394 ∨ v 402 ∨ v 509 ∨ v 508 ∨ v 475 ∨ ¬ v 378 ∨ ¬ v 380 ∨ v 507 ∨ v 59 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b550 : v 550 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b394 : ¬ v 394 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b402 : ¬ v 402 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b380 : v 380 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b36 : v 36 := u5x0 (d10124 v h) (neg2 b341) b509 b508 b507
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b29 : v 29 := u5x1 (d10362 v h) (neg2 b347) b477 b476 b475
  have b353 : v 353 := u2x1 h.g32.c2776 (neg2 b550)
  have b20 : v 20 := u3x2 h.g32.c2780 (neg2 b550) (neg2 b341)
  have b38 : v 38 := u5x0 (d10120 v h) (neg2 b353) b509 b508 b507
  have b30 : v 30 := u5x0 (d10365 v h) (neg2 b353) b477 b476 b475
  have b44 : ¬ v 44 := u4x2 h.g4.c383 (neg2 b20) (neg2 b21) (neg2 b45)
  have b46 : ¬ v 46 := u4x3 h.g5.c471 (neg2 b29) (neg2 b30) (neg2 b45)
  have b393 : ¬ v 393 := u2x0 h.g23.c2100 b44
  have b401 : ¬ v 401 := u2x0 h.g24.c2122 b46
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b11 : v 11 := u5x2 (d9722 v h) b59 (neg2 b380) b401 b402
  exact u4x4 h.g1.c104 (neg2 b7) (neg2 b11) (neg2 b36) (neg2 b38)

theorem d15391 (v : Nat → Prop) (h : Inputs v) : v 548 ∨ v 550 ∨ ¬ v 21 ∨ v 477 ∨ ¬ v 78 ∨ ¬ v 45 ∨ ¬ v 281 ∨ v 414 ∨ v 406 ∨ v 390 ∨ v 509 ∨ ¬ v 374 ∨ v 6 ∨ ¬ v 2 ∨ v 508 ∨ v 475 ∨ ¬ v 377 ∨ ¬ v 381 ∨ ¬ v 444 ∨ v 507 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b548 : ¬ v 548 := fun z => rejected (Or.inl z)
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b406 : ¬ v 406 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b390 : ¬ v 390 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b381 : v 381 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b36 : v 36 := u5x0 (d10124 v h) (neg2 b341) b509 b508 b507
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b29 : v 29 := u5x1 (d10362 v h) (neg2 b347) b477 b476 b475
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b547 : ¬ v 547 := u3x0 h.g31.c2753 (neg2 b376) b18
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b329 : ¬ v 329 := u20x0 (d15388 v h) b548 (neg2 b21) (neg2 b36) (neg2 b29) (neg2 b45) (neg2 b281) b406 b390 b509 (neg2 b374) b6 (neg2 b2) b508 (neg2 b377) (neg2 b381) (neg2 b444) b507 b59 b18
  have b86 : ¬ v 86 := u6x2 (d10147 v h) (neg2 b281) b18 b548 b547 b550
  have b422 : ¬ v 422 := u2x0 h.g25.c2216 b329
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b421 : v 421 := u5x4 (d9904 v h) b60 (neg2 b377) b6 b422
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b43 : v 43 := u2x1 h.g25.c2215 (neg2 b421)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b19 : ¬ v 19 := u4x0 h.g4.c379 (neg2 b21) (neg2 b43) (neg2 b45)
  have b27 : ¬ v 27 := u4x0 h.g5.c463 (neg2 b29) (neg2 b43) (neg2 b45)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b608 : ¬ v 608 := u3x0 h.g38.c3398 (neg2 b61) b27
  exact u21x21 (d15389 v h) (neg2 b173) b608 b207 b576 b27 (neg2 b21) (neg2 b29) b477 (neg2 b78) (neg2 b45) (neg2 b281) b414 b406 (neg2 b2) b475 (neg2 b381) b575 b206 b59 b18 b476

theorem d15392 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ v 283 ∨ ¬ v 78 ∨ v 529 ∨ ¬ v 3 ∨ ¬ v 45 ∨ ¬ v 281 ∨ v 414 ∨ ¬ v 374 ∨ v 6 ∨ ¬ v 2 ∨ v 508 ∨ v 587 ∨ v 579 ∨ v 475 ∨ ¬ v 378 ∨ ¬ v 377 ∨ v 615 ∨ ¬ v 380 ∨ ¬ v 381 ∨ ¬ v 444 ∨ v 33 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b529 : ¬ v 529 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b587 : ¬ v 587 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b615 : ¬ v 615 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b380 : v 380 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b381 : v 381 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b509 : ¬ v 509 := u3x0 h.g29.c2561 (neg2 b275) b33
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b406 : ¬ v 406 := u2x0 h.g24.c2134 b323
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b402 : ¬ v 402 := u2x0 h.g24.c2123 b323
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b614 : ¬ v 614 := u7x0 (d12906 v h) b477 b507 b475 b508 b509 b476
  have b36 : v 36 := u5x0 (d10124 v h) (neg2 b341) b509 b508 b507
  have b21 : v 21 := u27x0 (d15384 v h) (neg2 b36) b614 b477 b283 (neg2 b78) b529 (neg2 b3) (neg2 b45) (neg2 b281) b414 b402 (neg2 b347) (neg2 b275) b6 (neg2 b2) b587 b579 b475 (neg2 b377) b615 (neg2 b380) (neg2 b444) b33 b59 b18 b476
  have b550 : ¬ v 550 := u14x0 (d15390 v h) (neg2 b21) b477 (neg2 b45) b394 b402 b509 b508 b475 (neg2 b378) (neg2 b380) b507 b59 b476
  have b548 : v 548 := u23x0 (d15391 v h) b550 (neg2 b21) b477 (neg2 b78) (neg2 b45) (neg2 b281) b414 b406 b390 b509 (neg2 b374) b6 (neg2 b2) b508 b475 (neg2 b377) (neg2 b381) (neg2 b444) b507 b59 b18 b476
  have b64 : v 64 := u2x1 h.g32.c2759 (neg2 b548)
  have b19 : v 19 := u3x2 h.g32.c2763 (neg2 b548) (neg2 b61)
  have b22 : v 22 := u3x2 h.g26.c2305 (neg2 b444) (neg2 b64)
  have b43 : ¬ v 43 := u4x2 h.g4.c379 (neg2 b19) (neg2 b21) (neg2 b45)
  have b46 : ¬ v 46 := u4x3 h.g4.c387 (neg2 b21) (neg2 b22) (neg2 b45)
  have b389 : ¬ v 389 := u2x0 h.g23.c2089 b43
  have b401 : ¬ v 401 := u2x0 h.g24.c2122 b46
  have b5 : v 5 := u5x3 (d9716 v h) b59 (neg2 b377) b390 b389
  have b11 : v 11 := u5x2 (d9722 v h) b59 (neg2 b380) b401 b402
  exact u4x4 h.g0.c44 (neg2 b5) (neg2 b11) (neg2 b19) (neg2 b22)

theorem d15393 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ ¬ v 8 ∨ ¬ v 7 ∨ ¬ v 26 ∨ ¬ v 25 ∨ v 525 ∨ v 517 ∨ ¬ v 3 ∨ v 513 ∨ ¬ v 2 ∨ ¬ v 378 ∨ ¬ v 376 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b525 : ¬ v 525 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b517 : ¬ v 517 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b513 : ¬ v 513 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b514 : v 514 := u4x2 (d9770 v h) b63 b513 b33
  have b49 : v 49 := u2x1 h.g29.c2585 (neg2 b514)
  have b50 : ¬ v 50 := u4x3 h.g5.c477 (neg2 b25) (neg2 b26) (neg2 b49)
  have b52 : ¬ v 52 := u4x3 h.g3.c283 (neg2 b3) (neg2 b8) (neg2 b49)
  have b518 : ¬ v 518 := u2x0 h.g30.c2596 b50
  have b526 : ¬ v 526 := u2x0 h.g30.c2618 b52
  have b34 : v 34 := u5x2 (d9976 v h) b63 (neg2 b376) b517 b518
  have b36 : v 36 := u5x2 (d9984 v h) b63 (neg2 b378) b526 b525
  exact u4x4 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b34) (neg2 b36)

theorem d15394 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ v 614 ∨ v 548 ∨ ¬ v 21 ∨ ¬ v 63 ∨ v 311 ∨ ¬ v 8 ∨ ¬ v 7 ∨ ¬ v 293 ∨ ¬ v 45 ∨ ¬ v 281 ∨ ¬ v 275 ∨ v 6 ∨ ¬ v 2 ∨ v 508 ∨ ¬ v 58 ∨ v 60 ∨ ¬ v 61 ∨ v 33 ∨ v 59 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inl z))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b311 : ¬ v 311 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b509 : ¬ v 509 := u3x0 h.g29.c2561 (neg2 b275) b33
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b406 : ¬ v 406 := u2x0 h.g24.c2134 b323
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b547 : ¬ v 547 := u3x0 h.g31.c2753 (neg2 b376) b18
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  have b422 : ¬ v 422 := u2x0 h.g25.c2216 b329
  have b421 : v 421 := u5x4 (d9904 v h) b60 (neg2 b377) b6 b422
  have b43 : v 43 := u2x1 h.g25.c2215 (neg2 b421)
  have b19 : ¬ v 19 := u4x0 h.g4.c379 (neg2 b21) (neg2 b43) (neg2 b45)
  have b173 : v 173 := u16x0 (d15355 v h) (neg2 b45) (neg2 b43) b311 (neg2 b7) (neg2 b2) (neg2 b8) (neg2 b281) (neg2 b293) b6 b548 (neg2 b63) b547 (neg2 b58) (neg2 b61) b18
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b578 : v 578 := u5x2 (d10199 v h) b311 b576 b575 (neg2 b93)
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b39 : v 39 := u5x0 (d10125 v h) (neg2 b359) b509 b508 b507
  have b13 : ¬ v 13 := u4x1 h.g1.c105 (neg2 b7) (neg2 b36) (neg2 b39)
  have b405 : v 405 := u5x3 (d9724 v h) b59 (neg2 b381) b406 b13
  have b47 : v 47 := u2x1 h.g24.c2133 (neg2 b405)
  have b37 : ¬ v 37 := u4x0 h.g6.c528 (neg2 b39) (neg2 b45) (neg2 b47)
  have b35 : ¬ v 35 := u4x0 h.g6.c521 (neg2 b39) (neg2 b43) (neg2 b47)
  have b612 : ¬ v 612 := u3x0 h.g39.c3441 (neg2 b63) b37
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b102 : ¬ v 102 := u5x4 (d10274 v h) (neg2 b275) b33 b614 b612
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  exact u4x4 (d10000 v h) b102 b243 b242 b241

theorem d15395 (v : Nat → Prop) (h : Inputs v) : ¬ v 329 ∨ v 36 ∨ v 614 ∨ v 548 ∨ ¬ v 63 ∨ ¬ v 293 ∨ ¬ v 281 ∨ v 6 ∨ ¬ v 444 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b547 : ¬ v 547 := u3x0 h.g31.c2753 (neg2 b376) b18
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b550 : ¬ v 550 := u3x0 h.g32.c2778 (neg2 b329) b18
  have b576 : v 576 := u7x3 (d15336 v h) (neg2 b329) (neg2 b281) b6 b548 (neg2 b376) b18
  have b86 : ¬ v 86 := u6x2 (d10147 v h) (neg2 b281) b18 b548 b547 b550
  have b19 : v 19 := u3x2 h.g35.c3060 (neg2 b576) (neg2 b61)
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b37 : ¬ v 37 := u6x5 (d8223 v h) (neg2 b576) b172 b192 (neg2 b444) (neg2 b21)
  have b243 : ¬ v 243 := u3x0 (d11414 v h) (neg2 b19) (neg2 b173)
  have b612 : ¬ v 612 := u3x0 h.g39.c3441 (neg2 b63) b37
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  exact u5x5 (d10276 v h) b36 (neg2 b293) b614 b612 (neg2 b102)

theorem d15396 (v : Nat → Prop) (h : Inputs v) : v 614 ∨ v 548 ∨ ¬ v 63 ∨ v 311 ∨ ¬ v 8 ∨ ¬ v 7 ∨ ¬ v 293 ∨ ¬ v 45 ∨ ¬ v 281 ∨ ¬ v 275 ∨ v 6 ∨ ¬ v 2 ∨ v 508 ∨ ¬ v 58 ∨ ¬ v 444 ∨ v 33 ∨ v 59 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b614 : ¬ v 614 := fun z => rejected (Or.inl z)
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b311 : ¬ v 311 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b547 : ¬ v 547 := u3x0 h.g31.c2753 (neg2 b376) b18
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b36 : ¬ v 36 := u21x0 (d15394 v h) b614 b548 (neg2 b21) (neg2 b63) b311 (neg2 b8) (neg2 b7) (neg2 b293) (neg2 b45) (neg2 b281) (neg2 b275) b6 (neg2 b2) b508 (neg2 b58) b60 (neg2 b61) b33 b59 b18
  have b329 : ¬ v 329 := u10x0 (d15395 v h) b36 b614 b548 (neg2 b63) (neg2 b293) (neg2 b281) b6 (neg2 b444) b18
  have b422 : ¬ v 422 := u2x0 h.g25.c2216 b329
  have b421 : v 421 := u5x4 (d9904 v h) b60 (neg2 b377) b6 b422
  have b43 : v 43 := u2x1 h.g25.c2215 (neg2 b421)
  have b173 : v 173 := u16x0 (d15355 v h) (neg2 b45) (neg2 b43) b311 (neg2 b7) (neg2 b2) (neg2 b8) (neg2 b281) (neg2 b293) b6 b548 (neg2 b63) b547 (neg2 b58) (neg2 b61) b18
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b612 : v 612 := u5x3 (d10274 v h) (neg2 b275) b33 b614 (neg2 b102)
  have b37 : v 37 := u3x2 h.g39.c3441 (neg2 b612) (neg2 b63)
  have b35 : v 35 := u3x2 h.g39.c3439 (neg2 b612) (neg2 b61)
  exact u4x4 h.g6.c519 (neg2 b35) (neg2 b37) (neg2 b43) (neg2 b45)

theorem d15397 (v : Nat → Prop) (h : Inputs v) : ¬ v 614 ∨ ¬ v 8 ∨ ¬ v 7 ∨ ¬ v 45 ∨ v 410 ∨ ¬ v 347 ∨ v 509 ∨ v 508 ∨ ¬ v 382 ∨ v 60 ∨ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b410 : ¬ v 410 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b37 : v 37 := u3x2 h.g39.c3457 (neg2 b614) (neg2 b347)
  have b442 : ¬ v 442 := u2x0 h.g26.c2272 (neg2 b365)
  have b40 : v 40 := u5x0 (d12561 v h) (neg2 b382) b508 (neg2 b365) b509
  have b48 : ¬ v 48 := u4x3 h.g6.c529 (neg2 b37) (neg2 b40) (neg2 b45)
  have b409 : ¬ v 409 := u2x0 h.g24.c2144 b48
  have b441 : ¬ v 441 := u2x0 h.g25.c2270 b48
  have b15 : v 15 := u5x4 (d9726 v h) b59 (neg2 b382) b409 b410
  have b16 : v 16 := u5x3 (d9924 v h) b60 (neg2 b382) b442 b441
  exact u4x4 h.g0.c22 (neg2 b7) (neg2 b15) (neg2 b8) (neg2 b16)

theorem d15398 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 508 ∨ ¬ v 58 ∨ ¬ v 444 ∨ v 4 ∨ v 10 ∨ v 33 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b2 : v 2 := u7x0 (d15182 v h) b508 (neg2 b379) b60 b10 b33 b373
  have b382 : v 382 := u2x0 h.g37.c3248 (neg2 b58)
  have b587 : ¬ v 587 := u2x0 h.g36.c3165 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b615 : ¬ v 615 := u2x0 h.g39.c3462 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b599 : ¬ v 599 := u3x0 h.g37.c3306 (neg2 b376) b4
  have b571 : ¬ v 571 := u3x0 h.g34.c3009 (neg2 b376) b4
  have b543 : ¬ v 543 := u3x0 h.g31.c2712 (neg2 b376) b4
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b600 : ¬ v 600 := u3x0 h.g37.c3316 (neg2 b61) b6
  have b572 : ¬ v 572 := u3x0 h.g34.c3019 (neg2 b61) b6
  have b544 : ¬ v 544 := u3x0 h.g31.c2722 (neg2 b61) b6
  have b375 : ¬ v 375 := u11x0 (d15380 v h) b6 b508 (neg2 b58) (neg2 b444) b4 b10 b33 b59 b18 b476
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b513 : ¬ v 513 := u2x0 h.g29.c2581 (neg2 b275)
  have b509 : ¬ v 509 := u3x0 h.g29.c2561 (neg2 b275) b33
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b410 : ¬ v 410 := u2x0 h.g24.c2145 b323
  have b430 : ¬ v 430 := u2x0 h.g25.c2239 (neg2 b347)
  have b546 : ¬ v 546 := u3x0 h.g31.c2740 (neg2 b347) b10
  have b602 : ¬ v 602 := u3x0 h.g37.c3334 (neg2 b347) b10
  have b414 : ¬ v 414 := u3x0 h.g25.c2194 (neg2 b347) b10
  have b92 : ¬ v 92 := u8x4 (d13685 v h) (neg2 b347) b10 b4 b572 b571 b411 b60
  have b429 : v 429 := u5x4 (d9912 v h) b60 (neg2 b379) b10 b430
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b148 : ¬ v 148 := u2x0 h.g9.c802 b92
  have b281 : v 281 := u2x1 h.g25.c2235 (neg2 b429)
  have b45 : v 45 := u2x1 h.g25.c2237 (neg2 b429)
  have b299 : ¬ v 299 := u2x1 h.g25.c2236 (neg2 b429)
  have b3 : v 3 := u3x2 h.g24.c2183 (neg2 b413) (neg2 b275)
  have b517 : ¬ v 517 := u2x0 h.g29.c2592 (neg2 b281)
  have b99 : ¬ v 99 := u6x4 (d10251 v h) (neg2 b281) b4 b602 b600 b599
  have b85 : ¬ v 85 := u6x5 (d10140 v h) (neg2 b281) b4 b546 b544 b543
  have b525 : ¬ v 525 := u2x0 h.g30.c2613 b299
  have b529 : ¬ v 529 := u2x0 h.g30.c2624 b299
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b147 : ¬ v 147 := u2x0 h.g9.c799 b85
  have b78 : v 78 := u6x0 (d9812 v h) (neg2 b73) b149 b147 b148 b18
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b477 : v 477 := u25x0 (d15392 v h) b283 (neg2 b78) b529 (neg2 b3) (neg2 b45) (neg2 b281) b414 (neg2 b374) b6 (neg2 b2) b508 b587 b579 b475 (neg2 b378) (neg2 b377) b615 (neg2 b380) (neg2 b381) (neg2 b444) b33 b59 b18 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  have b26 : v 26 := u3x2 h.g28.c2436 (neg2 b477) (neg2 b281)
  have b7 : v 7 := u3x2 h.g23.c2059 (neg2 b374) (neg2 b293)
  have b8 : v 8 := u3x2 h.g24.c2185 (neg2 b413) (neg2 b293)
  have b311 : ¬ v 311 := u5x0 (d15257 v h) (neg2 b7) (neg2 b8) (neg2 b413) (neg2 b374)
  have b63 : v 63 := u13x0 (d15393 v h) (neg2 b8) (neg2 b7) (neg2 b26) (neg2 b25) b525 b517 (neg2 b3) b513 (neg2 b2) (neg2 b378) (neg2 b376) b33
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  have b614 : ¬ v 614 := u11x0 (d15397 v h) (neg2 b8) (neg2 b7) (neg2 b45) b410 (neg2 b347) b509 b508 (neg2 b382) b60 b59
  have b548 : v 548 := u18x1 (d15396 v h) b614 (neg2 b63) b311 (neg2 b8) (neg2 b7) (neg2 b293) (neg2 b45) (neg2 b281) (neg2 b275) b6 (neg2 b2) b508 (neg2 b58) (neg2 b444) b33 b59 b18
  have b19 : v 19 := u3x2 h.g32.c2763 (neg2 b548) (neg2 b61)
  have b43 : ¬ v 43 := u4x2 h.g4.c379 (neg2 b19) (neg2 b21) (neg2 b45)
  have b389 : ¬ v 389 := u2x0 h.g23.c2089 b43
  have b5 : v 5 := u5x3 (d9716 v h) b59 (neg2 b377) b390 b389
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  exact u6x6 (d6855 v h) b10 b27 (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)

end Cached8101.AsymSevenEight
