import PEqualNP.Research.L_meta_8101.L_meta_8101_AsymSevenEightRup26

namespace Cached8101.AsymSevenEight

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d14018 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ ¬ v 378 ∨ v 8 ∨ v 476 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b18 : ¬ v 18 := u7x0 (d13963 v h) b8 b476 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b21 : v 21 := u8x0 (d14004 v h) (neg2 b378) b8 b476 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b7 : v 7 := u7x0 (d13994 v h) b8 b476 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b5 : ¬ v 5 := u4x0 (d13879 v h) (neg2 b6) (neg2 b17) (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b1 : ¬ v 1 := u4x0 h.g0.c31 (neg2 b7) (neg2 b17) (neg2 b20)
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  have b36 : ¬ v 36 := u15x0 (d14014 v h) b1 (neg2 b208) b10 (neg2 b21) (neg2 b378) (neg2 b7) b19 b18 b8 b476 b33 b5 (neg2 b6) (neg2 b69)
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b13 : ¬ v 13 := u15x0 (d14016 v h) b36 b9 b1 (neg2 b208) b10 (neg2 b378) b19 b18 b8 b476 b33 b5 (neg2 b6) (neg2 b69)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b444 : ¬ v 444 := u15x0 (d14017 v h) b178 b253 b9 b1 b10 (neg2 b378) b475 (neg2 b85) (neg2 b2) b8 b476 b33 b5 (neg2 b69)
  have b576 : v 576 := u9x0 (d13846 v h) b444 b411 (neg2 b208) b476 b8 b19 b18 (neg2 b69)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b79 : ¬ v 79 := u2x1 h.g35.c3057 (neg2 b576)
  have b57 : v 57 := u2x0 h.g7.c596 (neg2 b65)
  have b72 : v 72 := u2x0 h.g8.c734 (neg2 b65)
  have b373 : ¬ v 373 := u3x0 h.g23.c2054 (neg2 b65) b13
  have b540 : ¬ v 540 := u3x0 h.g31.c2684 (neg2 b65) b13
  have b179 : v 179 := u6x2 (d9832 v h) b79 (neg2 b57) b177 b5 b178
  have b63 : v 63 := u7x0 (d13534 v h) b33 b9 b540 b373 b1 (neg2 b84)
  have b15 : v 15 := u2x1 h.g10.c931 (neg2 b179)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b4 : v 4 := u8x5 (d13505 v h) b544 b8 (neg2 b378) b476 b475 (neg2 b85) b60
  have b16 : ¬ v 16 := u4x3 h.g0.c13 (neg2 b2) (neg2 b15) (neg2 b4)
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b81 : v 81 := u6x0 (d9884 v h) (neg2 b72) b254 b10 b252 b253
  have b508 : ¬ v 508 := u2x0 h.g29.c2552 (neg2 b81)
  have b379 : v 379 := u2x0 h.g29.c2532 (neg2 b81)
  exact u8x8 (d12961 v h) b33 b9 (neg2 b379) b508 b540 b373 b1 (neg2 b84)

theorem d14019 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 29 ∨ v 189 ∨ ¬ v 102 ∨ v 508 ∨ ¬ v 36 ∨ v 10 ∨ v 411 ∨ ¬ v 7 ∨ v 19 ∨ v 18 ∨ v 8 ∨ v 476 ∨ v 507 ∨ v 5 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b576 : v 576 := u7x0 (d13720 v h) b411 b8 b476 b18 b20 (neg2 b69)
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b79 : ¬ v 79 := u2x1 h.g35.c3057 (neg2 b576)
  have b61 : ¬ v 61 := u3x1 h.g35.c3060 (neg2 b576) b19
  have b57 : v 57 := u2x0 h.g7.c596 (neg2 b65)
  have b74 : v 74 := u2x0 h.g11.c1010 (neg2 b65)
  have b75 : v 75 := u2x0 h.g13.c1148 (neg2 b65)
  have b178 : v 178 := u6x5 (d9832 v h) b79 (neg2 b57) b179 b177 b5
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b39 : ¬ v 39 := u4x3 h.g1.c105 (neg2 b7) (neg2 b13) (neg2 b36)
  have b27 : v 27 := u13x0 (d14003 v h) (neg2 b13) (neg2 b74) b79 b444 b189 b411 b475 b187 (neg2 b2) b18 b476 b60
  have b193 : ¬ v 193 := u2x0 h.g11.c970 b39
  have b612 : ¬ v 612 := u3x0 h.g39.c3443 (neg2 b65) b39
  have b35 : v 35 := u6x4 (d9844 v h) b79 (neg2 b75) b193 b194 b192
  have b37 : ¬ v 37 := u4x3 h.g5.c435 (neg2 b27) (neg2 b29) (neg2 b35)
  have b347 : v 347 := u9x2 (d13822 v h) b508 b612 b37 b34 (neg2 b102) b411 b507 b60
  have b281 : ¬ v 281 := u7x0 (d12167 v h) b37 b34 b507 (neg2 b102) b508 b612
  have b414 : ¬ v 414 := u3x0 h.g25.c2194 (neg2 b347) b10
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  exact u4x4 (d10417 v h) b60 b414 b413 b411

theorem d14020 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ v 158 ∨ v 9 ∨ v 1 ∨ ¬ v 20 ∨ v 159 ∨ v 149 ∨ v 34 ∨ v 508 ∨ ¬ v 36 ∨ v 18 ∨ v 33 ∨ v 5 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inl z))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b373 : ¬ v 373 := u3x0 h.g23.c2050 (neg2 b61) b5
  have b540 : ¬ v 540 := u3x0 h.g31.c2681 (neg2 b61) b5
  have b78 : v 78 := u11x0 (d14007 v h) b159 b149 (neg2 b75) (neg2 b73) b34 (neg2 b36) b158 (neg2 b20) b18 b148
  have b379 : ¬ v 379 := u8x2 (d12961 v h) b33 b9 b508 b540 b373 b1 (neg2 b84)
  exact u2x2 h.g29.c2529 b379 (neg2 b78)

theorem d14021 (v : Nat → Prop) (h : Inputs v) : ¬ v 544 ∨ v 158 ∨ ¬ v 20 ∨ v 159 ∨ v 149 ∨ v 34 ∨ ¬ v 36 ∨ v 18 ∨ v 148 := by
  apply Classical.byContradiction
  intro rejected
  have b544 : v 544 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b148 : ¬ v 148 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b78 : ¬ v 78 := u2x1 h.g31.c2719 (neg2 b544)
  have b73 : v 73 := u2x0 h.g10.c871 (neg2 b64)
  have b75 : v 75 := u2x0 h.g13.c1147 (neg2 b64)
  exact u11x11 (d14007 v h) b78 b159 b149 (neg2 b75) (neg2 b73) b34 (neg2 b36) b158 (neg2 b20) b18 b148

theorem d14022 (v : Nat → Prop) (h : Inputs v) : v 74 ∨ v 9 ∨ v 1 ∨ v 33 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : ¬ v 74 := fun z => rejected (Or.inl z)
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b64 : ¬ v 64 := u2x1 h.g11.c1009 b74
  have b59 : ¬ v 59 := u2x1 h.g11.c1004 b74
  have b63 : ¬ v 63 := u2x1 h.g11.c1008 b74
  have b540 : ¬ v 540 := u2x0 h.g31.c2677 b64
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  exact u7x7 (d13534 v h) b63 b33 b9 b540 b373 b1 (neg2 b84)

theorem d14023 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 444 ∨ ¬ v 13 ∨ ¬ v 74 ∨ ¬ v 101 ∨ v 411 ∨ v 19 ∨ v 18 ∨ v 476 ∨ v 5 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b79 : v 79 := u13x3 (d14003 v h) b27 (neg2 b13) (neg2 b74) b444 b189 b411 b475 b187 (neg2 b2) b18 b476 b60
  have b288 : ¬ v 288 := u3x0 h.g16.c1391 (neg2 b74) b27
  have b336 : ¬ v 336 := u3x0 h.g20.c1763 (neg2 b74) b27
  have b289 : ¬ v 289 := u3x0 h.g16.c1398 (neg2 b79) b19
  have b337 : ¬ v 337 := u3x0 h.g20.c1770 (neg2 b79) b19
  have b287 : ¬ v 287 := u7x6 (d10023 v h) b5 (neg2 b84) b292 b291 b289 b288
  have b335 : ¬ v 335 := u7x4 (d10079 v h) b5 (neg2 b84) b340 b337 b339 b336
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  exact u4x4 (d10342 v h) b335 b445 b443 b444

theorem d14024 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 360 ∨ v 312 ∨ v 14 ∨ v 90 ∨ v 39 ∨ v 37 ∨ ¬ v 102 ∨ v 34 ∨ v 508 ∨ v 10 ∨ v 411 ∨ v 18 ∨ v 507 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b360 : ¬ v 360 := fun z => rejected (Or.inr (Or.inl z))
  have b312 : ¬ v 312 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b316 : ¬ v 316 := u3x0 h.g18.c1603 (neg2 b102) b39
  have b364 : ¬ v 364 := u3x0 h.g22.c1975 (neg2 b102) b39
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b379 : v 379 := u2x0 h.g29.c2529 (neg2 b78)
  have b313 : ¬ v 313 := u3x0 h.g18.c1578 (neg2 b78) b14
  have b361 : ¬ v 361 := u3x0 h.g22.c1950 (neg2 b78) b14
  have b612 : v 612 := u10x3 (d14012 v h) (neg2 b102) (neg2 b379) b508 b34 b37 b10 b411 b507 b60
  have b311 : ¬ v 311 := u6x5 (d10051 v h) b14 (neg2 b85) b316 b312 b313
  have b359 : ¬ v 359 := u5x2 (d10105 v h) b90 b364 b361 b360
  have b65 : ¬ v 65 := u3x1 h.g39.c3443 (neg2 b612) b39
  have b578 : ¬ v 578 := u2x0 h.g35.c3073 b359
  have b576 : ¬ v 576 := u2x0 h.g35.c3056 b65
  exact u5x5 (d10199 v h) b311 b576 b578 b575 (neg2 b93)

theorem d14025 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 9 ∨ v 1 ∨ v 33 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b64 : ¬ v 64 := u2x1 h.g13.c1147 b75
  have b59 : ¬ v 59 := u2x1 h.g13.c1142 b75
  have b63 : ¬ v 63 := u2x1 h.g13.c1146 b75
  have b540 : ¬ v 540 := u2x0 h.g31.c2677 b64
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  exact u7x7 (d13534 v h) b63 b33 b9 b540 b373 b1 (neg2 b84)

theorem d14026 (v : Nat → Prop) (h : Inputs v) : v 73 ∨ v 9 ∨ v 1 ∨ v 33 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : ¬ v 73 := fun z => rejected (Or.inl z)
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b64 : ¬ v 64 := u2x1 h.g10.c871 b73
  have b59 : ¬ v 59 := u2x1 h.g10.c866 b73
  have b63 : ¬ v 63 := u2x1 h.g10.c870 b73
  have b540 : ¬ v 540 := u2x0 h.g31.c2677 b64
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  exact u7x7 (d13534 v h) b63 b33 b9 b540 b373 b1 (neg2 b84)

theorem d14027 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 73 ∨ ¬ v 75 ∨ v 37 ∨ ¬ v 20 ∨ v 159 ∨ v 149 ∨ ¬ v 102 ∨ v 508 ∨ ¬ v 36 ∨ v 10 ∨ ¬ v 378 ∨ ¬ v 7 ∨ v 18 ∨ v 8 ∨ v 476 ∨ v 507 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b39 : ¬ v 39 := u4x3 h.g1.c105 (neg2 b7) (neg2 b13) (neg2 b36)
  have b158 : ¬ v 158 := u2x0 h.g9.c832 b39
  have b312 : ¬ v 312 := u3x0 h.g18.c1573 (neg2 b75) b39
  have b360 : ¬ v 360 := u3x0 h.g22.c1945 (neg2 b75) b39
  have b544 : ¬ v 544 := u9x0 (d14021 v h) b158 (neg2 b20) b159 b149 b34 (neg2 b36) b18 b148
  have b78 : v 78 := u11x0 (d14007 v h) b159 b149 (neg2 b75) (neg2 b73) b34 (neg2 b36) b158 (neg2 b20) b18 b148
  have b4 : v 4 := u8x5 (d13505 v h) b544 b8 (neg2 b378) b476 b475 (neg2 b85) b60
  have b90 : ¬ v 90 := u4x0 (d9413 v h) (neg2 b4) (neg2 b69) (neg2 b137)
  have b14 : ¬ v 14 := u4x3 h.g0.c12 (neg2 b2) (neg2 b13) (neg2 b4)
  exact u15x15 (d14024 v h) (neg2 b78) b360 b312 b14 b90 b39 b37 (neg2 b102) b34 b508 b10 b411 b18 b507 (neg2 b69)

theorem d14028 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ v 178 ∨ v 9 ∨ v 1 ∨ ¬ v 20 ∨ v 159 ∨ v 149 ∨ v 34 ∨ v 508 ∨ ¬ v 36 ∨ v 10 ∨ ¬ v 378 ∨ v 18 ∨ v 8 ∨ v 476 ∨ v 33 ∨ v 5 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b178 : ¬ v 178 := fun z => rejected (Or.inr (Or.inl z))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b253 : v 253 := u15x2 (d14017 v h) (neg2 b444) b178 b9 b1 b10 (neg2 b378) b475 (neg2 b85) (neg2 b2) b8 b476 b33 b5 (neg2 b69)
  have b158 : v 158 := u14x1 (d14020 v h) (neg2 b61) b9 b1 (neg2 b20) b159 b149 b34 b508 (neg2 b36) b18 b33 b5 (neg2 b69)
  have b95 : v 95 := u2x1 h.g14.c1216 (neg2 b253)
  exact u2x2 h.g9.c831 (neg2 b158) (neg2 b95)

theorem d14029 (v : Nat → Prop) (h : Inputs v) : ¬ v 544 ∨ ¬ v 73 ∨ v 37 ∨ ¬ v 20 ∨ v 149 ∨ ¬ v 102 ∨ v 34 ∨ v 508 ∨ ¬ v 36 ∨ v 10 ∨ v 411 ∨ v 18 ∨ v 507 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b544 : v 544 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b78 : ¬ v 78 := u2x1 h.g31.c2719 (neg2 b544)
  have b63 : ¬ v 63 := u3x1 h.g31.c2724 (neg2 b544) b10
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b612 : v 612 := u10x3 (d14012 v h) (neg2 b102) (neg2 b379) b508 b34 b37 b10 b411 b507 b60
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  exact u3x3 h.g39.c3442 (neg2 b612) (neg2 b64) b38

theorem d14030 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ v 9 ∨ v 1 ∨ v 508 ∨ v 33 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b540 : ¬ v 540 := u2x0 h.g31.c2678 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  exact u8x8 (d12961 v h) b33 b9 (neg2 b379) b508 b540 b373 b1 (neg2 b84)

theorem d14031 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ v 8 ∨ v 476 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b7 : v 7 := u7x0 (d13994 v h) b8 b476 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b18 : ¬ v 18 := u7x0 (d13963 v h) b8 b476 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b5 : ¬ v 5 := u4x0 (d13879 v h) (neg2 b6) (neg2 b17) (neg2 b69)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b21 : v 21 := u8x0 (d14004 v h) (neg2 b378) b8 b476 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b208 : ¬ v 208 := u8x0 (d14018 v h) (neg2 b378) b8 b476 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b508 : ¬ v 508 := u6x2 (d10511 v h) b476 b475 b208 b207 b206
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b159 : ¬ v 159 := u2x0 h.g9.c833 b99
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b20 : v 20 := u16x0 (d14019 v h) (neg2 b29) b189 (neg2 b102) b508 (neg2 b36) b10 b411 (neg2 b7) b19 b18 b8 b476 b507 b5 (neg2 b69)
  have b1 : ¬ v 1 := u4x0 h.g0.c31 (neg2 b7) (neg2 b17) (neg2 b20)
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b75 : v 75 := u5x0 (d14025 v h) b9 b1 b33 (neg2 b84)
  have b73 : v 73 := u5x0 (d14026 v h) b9 b1 b33 (neg2 b84)
  have b13 : ¬ v 13 := u18x0 (d14027 v h) (neg2 b73) (neg2 b75) b37 (neg2 b20) b159 b149 (neg2 b102) b508 (neg2 b36) b10 (neg2 b378) (neg2 b7) b18 b8 b476 b507 (neg2 b69)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b444 : ¬ v 444 := u18x0 (d14028 v h) b178 b9 b1 (neg2 b20) b159 b149 b34 b508 (neg2 b36) b10 (neg2 b378) b18 b8 b476 b33 b5 (neg2 b69)
  have b58 : ¬ v 58 := u6x0 (d14030 v h) b9 b1 b508 b33 (neg2 b84)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b22 : ¬ v 22 := u4x1 h.g4.c356 (neg2 b20) (neg2 b36) (neg2 b38)
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b79 : ¬ v 79 := u6x0 (d9813 v h) (neg2 b73) b149 b147 b148 b18
  have b78 : v 78 := u6x0 (d9812 v h) (neg2 b73) b149 b147 b148 b18
  have b179 : v 179 := u6x2 (d9832 v h) b79 (neg2 b57) b177 b5 b178
  have b379 : v 379 := u2x0 h.g29.c2529 (neg2 b78)
  have b15 : v 15 := u2x1 h.g10.c931 (neg2 b179)
  have b612 : v 612 := u10x3 (d14012 v h) (neg2 b102) (neg2 b379) b508 b34 b37 b10 b411 b507 b60
  have b24 : ¬ v 24 := u4x3 h.g0.c50 (neg2 b7) (neg2 b15) (neg2 b20)
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b576 : ¬ v 576 := u3x0 h.g35.c3064 (neg2 b66) b24
  have b329 : ¬ v 329 := u8x0 (d11247 v h) b19 b443 b575 (neg2 b93) b576 b444 b18
  have b281 : ¬ v 281 := u8x0 (d13446 v h) b576 b444 b18 b443 b575 b19 (neg2 b93)
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  exact u4x4 (d10417 v h) b60 b414 b413 b411

theorem d14032 (v : Nat → Prop) (h : Inputs v) : ¬ v 99 ∨ v 297 ∨ v 345 ∨ v 343 ∨ v 342 ∨ v 295 ∨ v 294 ∨ v 475 ∨ ¬ v 85 ∨ v 8 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b297 : ¬ v 297 := fun z => rejected (Or.inr (Or.inl z))
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b343 : ¬ v 343 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b295 : ¬ v 295 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b294 : ¬ v 294 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b346 : ¬ v 346 := u3x0 h.g21.c1835 (neg2 b99) b8
  have b298 : ¬ v 298 := u3x0 h.g16.c1463 (neg2 b99) b8
  have b341 : ¬ v 341 := u7x4 (d10088 v h) b8 (neg2 b85) b342 b343 b345 b346
  have b293 : ¬ v 293 := u7x4 (d10032 v h) b8 (neg2 b85) b298 b295 b297 b294
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  exact u2x2 h.g28.c2434 (neg2 b477) b293

theorem d14033 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ ¬ v 27 ∨ ¬ v 38 ∨ ¬ v 102 ∨ ¬ v 20 ∨ v 343 ∨ v 342 ∨ v 295 ∨ v 294 ∨ ¬ v 73 ∨ v 78 ∨ v 475 ∨ ¬ v 85 ∨ v 18 ∨ v 8 ∨ v 476 ∨ ¬ v 173 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b343 : ¬ v 343 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b295 : ¬ v 295 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b294 : ¬ v 294 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b99 : ¬ v 99 := u11x0 (d14032 v h) b297 b345 b343 b342 b295 b294 b475 (neg2 b85) b8 b476
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b36 : ¬ v 36 := u4x2 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b38)
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b341 : ¬ v 341 := u7x4 (d10088 v h) b8 (neg2 b85) b342 b343 b345 b346
  have b293 : ¬ v 293 := u7x4 (d10032 v h) b8 (neg2 b85) b298 b295 b297 b294
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  exact u2x2 h.g28.c2434 (neg2 b477) b293

theorem d14035 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ v 159 ∨ v 149 ∨ v 158 ∨ ¬ v 20 ∨ ¬ v 75 ∨ ¬ v 73 ∨ v 78 ∨ ¬ v 7 ∨ ¬ v 2 ∨ v 18 ∨ v 148 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inl z))
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b148 : ¬ v 148 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  exact u11x11 (d14007 v h) b78 b159 b149 (neg2 b75) (neg2 b73) b34 (neg2 b36) b158 (neg2 b20) b18 b148

theorem d14036 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ ¬ v 20 ∨ v 343 ∨ v 342 ∨ v 295 ∨ v 294 ∨ ¬ v 75 ∨ ¬ v 73 ∨ v 58 ∨ v 78 ∨ ¬ v 7 ∨ v 18 ∨ v 8 ∨ v 476 ∨ v 33 ∨ v 123 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b343 : ¬ v 343 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b295 : ¬ v 295 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b294 : ¬ v 294 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b99 : ¬ v 99 := u11x0 (d14032 v h) b297 b345 b343 b342 b295 b294 b475 (neg2 b85) b8 b476
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b159 : ¬ v 159 := u2x0 h.g9.c833 b99
  have b36 : ¬ v 36 := u12x0 (d14035 v h) b159 b149 b158 (neg2 b20) (neg2 b75) (neg2 b73) b78 (neg2 b7) (neg2 b2) b18 b148
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b38 : ¬ v 38 := u17x2 (d14033 v h) (neg2 b208) (neg2 b27) (neg2 b102) (neg2 b20) b343 b342 b295 b294 (neg2 b73) b78 b475 (neg2 b85) b18 b8 b476 (neg2 b173)
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  exact u2x2 h.g8.c691 (neg2 b122) b38

theorem d14037 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 476 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b5 : ¬ v 5 := u4x0 (d13879 v h) (neg2 b6) (neg2 b17) (neg2 b69)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b18 : ¬ v 18 := u7x0 (d13963 v h) b8 b476 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b7 : v 7 := u7x0 (d13994 v h) b8 b476 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b378 : ¬ v 378 := u7x0 (d14031 v h) b8 b476 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b78 : ¬ v 78 := u2x1 h.g27.c2403 b378
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b294 : ¬ v 294 := u2x0 h.g16.c1428 (neg2 b62)
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b342 : ¬ v 342 := u2x0 h.g20.c1800 (neg2 b62)
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b20 : v 20 := u8x0 (d9531 v h) (neg2 b93) b575 b476 b475 b19 (neg2 b62) b443
  have b208 : ¬ v 208 := u17x0 (d14036 v h) (neg2 b20) b343 b342 b295 b294 (neg2 b75) (neg2 b73) b58 b78 (neg2 b7) b18 b8 b476 b33 b123 (neg2 b69)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  exact u4x4 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36) (neg2 b38)

theorem d14038 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 7 ∨ ¬ v 36 ∨ ¬ v 208 ∨ ¬ v 18 ∨ v 476 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b8 : v 8 := u6x0 (d14037 v h) b476 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b3 : ¬ v 3 := u4x0 h.g2.c171 (neg2 b8) (neg2 b17) (neg2 b20)
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b26 : v 26 := u3x2 h.g9.c770 (neg2 b138) (neg2 b94)
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b443 : ¬ v 443 := u3x1 (d10454 v h) b411 (neg2 b138)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b444 : ¬ v 444 := u4x0 (d13658 v h) (neg2 b138) b411 b60
  have b19 : ¬ v 19 := u4x2 h.g2.c182 (neg2 b6) (neg2 b8) (neg2 b20)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b263 : ¬ v 263 := u2x0 h.g14.c1245 (neg2 b94)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b5 : ¬ v 5 := u4x0 (d13879 v h) (neg2 b6) (neg2 b17) (neg2 b69)
  have b70 : ¬ v 70 := u2x0 (d9093 v h) b5
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b508 : ¬ v 508 := u12x0 (d13757 v h) b88 (neg2 b26) (neg2 b27) b263 b21 (neg2 b8) b253 (neg2 b18) (neg2 b20) (neg2 b6) b258
  have b63 : v 63 := u9x2 (d13809 v h) (neg2 b36) b444 b443 b21 (neg2 b18) (neg2 b20) (neg2 b17) (neg2 b376)
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b347 : v 347 := u21x5 (d13759 v h) b88 (neg2 b26) (neg2 b27) b263 b345 b21 b576 b7 (neg2 b8) (neg2 b102) b253 b443 b444 b70 b476 (neg2 b18) (neg2 b20) (neg2 b6) (neg2 b17) (neg2 b69)
  have b575 : v 575 := u9x0 (d13753 v h) b21 b508 b576 b19 b443 b444 b507 (neg2 b93)
  have b445 : v 445 := u5x2 (d10345 v h) b21 (neg2 b347) b443 b444
  have b287 : ¬ v 287 := u3x0 (d11561 v h) (neg2 b376) (neg2 b575)
  exact u2x2 h.g26.c2308 (neg2 b445) b287

theorem d14039 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 36 ∨ ¬ v 208 ∨ ¬ v 18 ∨ v 476 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b8 : v 8 := u6x0 (d14037 v h) b476 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b3 : ¬ v 3 := u4x0 h.g2.c171 (neg2 b8) (neg2 b17) (neg2 b20)
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b571 : ¬ v 571 := u2x0 (d8450 v h) b3
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b4 : ¬ v 4 := u4x0 h.g2.c177 (neg2 b8) (neg2 b18) (neg2 b20)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b21 : v 21 := u10x0 (d14038 v h) b7 (neg2 b36) (neg2 b208) (neg2 b18) b476 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  have b347 : ¬ v 347 := u11x0 (d13772 v h) b33 b34 b10 b4 (neg2 b92) b571 b411 (neg2 b18) (neg2 b17) b60
  have b63 : v 63 := u7x2 (d13506 v h) b347 b33 b34 (neg2 b17) (neg2 b18) (neg2 b376)
  have b72 : v 72 := u2x0 h.g8.c732 (neg2 b63)
  have b74 : v 74 := u2x0 h.g11.c1008 (neg2 b63)
  exact u13x13 (d13821 v h) (neg2 b94) b33 b7 (neg2 b8) b3 (neg2 b21) (neg2 b74) (neg2 b72) (neg2 b18) (neg2 b20) (neg2 b6) (neg2 b17) (neg2 b69)

theorem d14040 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ ¬ v 36 ∨ ¬ v 208 ∨ ¬ v 18 ∨ ¬ v 8 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b3 : ¬ v 3 := u4x0 h.g2.c171 (neg2 b8) (neg2 b17) (neg2 b20)
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b26 : v 26 := u3x2 h.g9.c770 (neg2 b138) (neg2 b94)
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b443 : ¬ v 443 := u3x1 (d10454 v h) b411 (neg2 b138)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b444 : ¬ v 444 := u4x0 (d13658 v h) (neg2 b138) b411 b60
  have b19 : ¬ v 19 := u4x2 h.g2.c182 (neg2 b6) (neg2 b8) (neg2 b20)
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b263 : ¬ v 263 := u2x0 h.g14.c1245 (neg2 b94)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b5 : ¬ v 5 := u4x0 (d13879 v h) (neg2 b6) (neg2 b17) (neg2 b69)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b508 : ¬ v 508 := u12x0 (d13757 v h) b88 (neg2 b26) (neg2 b27) b263 b21 (neg2 b8) b253 (neg2 b18) (neg2 b20) (neg2 b6) b258
  have b63 : v 63 := u9x2 (d13809 v h) (neg2 b36) b444 b443 b21 (neg2 b18) (neg2 b20) (neg2 b17) (neg2 b376)
  have b336 : ¬ v 336 := u2x0 h.g20.c1756 (neg2 b63)
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b575 : v 575 := u9x0 (d13753 v h) b21 b508 b576 b19 b443 b444 b507 (neg2 b93)
  have b83 : ¬ v 83 := u2x1 h.g34.c3048 (neg2 b575)
  have b287 : ¬ v 287 := u3x0 (d11561 v h) (neg2 b376) (neg2 b575)
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b335 : ¬ v 335 := u7x4 (d10079 v h) b5 (neg2 b84) b340 b337 b339 b336
  exact u4x4 (d10342 v h) b335 b445 b443 b444

theorem d14041 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 208 ∨ ¬ v 18 ∨ v 476 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b8 : v 8 := u6x0 (d14037 v h) b476 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b3 : ¬ v 3 := u4x0 h.g2.c171 (neg2 b8) (neg2 b17) (neg2 b20)
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b26 : v 26 := u3x2 h.g9.c770 (neg2 b138) (neg2 b94)
  have b571 : ¬ v 571 := u2x0 (d8450 v h) b3
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b4 : ¬ v 4 := u4x0 h.g2.c177 (neg2 b8) (neg2 b18) (neg2 b20)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b263 : ¬ v 263 := u2x0 h.g14.c1245 (neg2 b94)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b7 : v 7 := u9x0 (d14039 v h) (neg2 b36) (neg2 b208) (neg2 b18) b476 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b1 : ¬ v 1 := u4x0 h.g0.c31 (neg2 b7) (neg2 b17) (neg2 b20)
  have b21 : v 21 := u9x0 (d14040 v h) (neg2 b36) (neg2 b208) (neg2 b18) (neg2 b8) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  have b29 : ¬ v 29 := u4x3 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b26)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b63 : v 63 := u8x0 (d13819 v h) b9 b1 b33 b34 (neg2 b18) (neg2 b17) (neg2 b69)
  have b74 : v 74 := u5x0 (d14022 v h) b9 b1 b33 (neg2 b84)
  have b347 : ¬ v 347 := u11x0 (d13772 v h) b33 b34 b10 b4 (neg2 b92) b571 b411 (neg2 b18) (neg2 b17) b60
  have b612 : ¬ v 612 := u3x0 h.g39.c3441 (neg2 b63) b37
  have b72 : v 72 := u2x0 h.g8.c732 (neg2 b63)
  have b508 : v 508 := u9x0 (d13822 v h) b612 b347 b37 b34 (neg2 b102) b411 b507 b60
  have b81 : v 81 := u10x0 (d13779 v h) b29 (neg2 b27) b263 b88 b10 (neg2 b74) (neg2 b72) b253 (neg2 b6)
  exact u2x2 h.g29.c2552 (neg2 b508) (neg2 b81)

theorem d14043 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ v 508 ∨ v 21 ∨ v 7 ∨ v 298 ∨ v 346 ∨ v 443 ∨ v 444 ∨ v 297 ∨ v 19 ∨ v 345 ∨ v 475 ∨ v 476 ∨ v 507 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b298 : ¬ v 298 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b346 : ¬ v 346 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b297 : ¬ v 297 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b575 : ¬ v 575 := u10x0 (d13944 v h) (neg2 b63) b7 b346 b298 b345 b297 b475 b476 (neg2 b84)
  exact u9x9 (d13753 v h) b575 b21 b508 b576 b19 b443 b444 b507 (neg2 b93)

theorem d14044 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 7 ∨ v 36 ∨ v 25 ∨ v 297 ∨ v 3 ∨ v 345 ∨ ¬ v 20 ∨ ¬ v 94 ∨ ¬ v 378 ∨ v 475 ∨ ¬ v 18 ∨ ¬ v 8 ∨ v 476 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b297 : ¬ v 297 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b26 : v 26 := u3x2 h.g9.c770 (neg2 b138) (neg2 b94)
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b443 : ¬ v 443 := u3x1 (d10454 v h) b411 (neg2 b138)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b444 : ¬ v 444 := u4x0 (d13658 v h) (neg2 b138) b411 b60
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b28 : ¬ v 28 := u4x3 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b27)
  have b579 : ¬ v 579 := u3x0 h.g35.c3093 (neg2 b378) b28
  have b571 : ¬ v 571 := u2x0 (d8450 v h) b3
  have b19 : ¬ v 19 := u4x2 h.g2.c182 (neg2 b6) (neg2 b8) (neg2 b20)
  have b4 : ¬ v 4 := u4x0 h.g2.c177 (neg2 b8) (neg2 b18) (neg2 b20)
  have b263 : ¬ v 263 := u2x0 h.g14.c1245 (neg2 b94)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b508 : ¬ v 508 := u12x0 (d13757 v h) b88 (neg2 b26) (neg2 b27) b263 b21 (neg2 b8) b253 (neg2 b18) (neg2 b20) (neg2 b6) b258
  have b59 : v 59 := u9x8 (d13513 v h) b508 b33 b36 (neg2 b378) b7 b476 b475 b507
  have b572 : ¬ v 572 := u3x0 h.g34.c3017 (neg2 b59) b3
  have b580 : ¬ v 580 := u3x0 h.g35.c3099 (neg2 b59) b25
  have b63 : ¬ v 63 := u15x0 (d14043 v h) b508 b21 b7 b298 b346 b443 b444 b297 b19 b345 b475 b476 b507 (neg2 b69)
  have b29 : v 29 := u9x8 (d5713 v h) b507 (neg2 b94) b579 b475 b580 b476 b63 b28
  have b10 : ¬ v 10 := u4x1 h.g2.c211 (neg2 b6) (neg2 b27) (neg2 b29)
  have b347 : ¬ v 347 := u8x0 (d13685 v h) b10 b4 b572 (neg2 b92) b571 b411 b60
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b445 : ¬ v 445 := u3x0 h.g26.c2312 (neg2 b299) b21
  exact u9x9 (d12027 v h) (neg2 b299) b3 b571 b443 b444 b445 b137 b10 (neg2 b59)

theorem d14045 (v : Nat → Prop) (h : Inputs v) : v 508 ∨ v 29 ∨ v 10 ∨ v 7 ∨ v 36 ∨ v 25 ∨ ¬ v 92 ∨ v 28 ∨ v 4 ∨ v 3 ∨ ¬ v 94 ∨ ¬ v 378 ∨ v 475 ∨ v 476 ∨ v 33 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : ¬ v 508 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b59 : v 59 := u9x8 (d13513 v h) b508 b33 b36 (neg2 b378) b7 b476 b475 b507
  exact u14x14 (d13767 v h) (neg2 b59) b508 b29 b28 b25 (neg2 b94) b10 b4 (neg2 b92) b3 b476 b475 b507 b60

theorem d14046 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 36 ∨ v 25 ∨ v 297 ∨ v 3 ∨ v 345 ∨ ¬ v 20 ∨ ¬ v 94 ∨ ¬ v 378 ∨ v 475 ∨ ¬ v 18 ∨ ¬ v 8 ∨ v 476 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b297 : ¬ v 297 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b26 : v 26 := u3x2 h.g9.c770 (neg2 b138) (neg2 b94)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b28 : ¬ v 28 := u4x3 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b27)
  have b4 : ¬ v 4 := u4x0 h.g2.c177 (neg2 b8) (neg2 b18) (neg2 b20)
  have b263 : ¬ v 263 := u2x0 h.g14.c1245 (neg2 b94)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b21 : v 21 := u17x0 (d14044 v h) b7 b36 b25 b297 b3 b345 (neg2 b20) (neg2 b94) (neg2 b378) b475 (neg2 b18) (neg2 b8) b476 b33 (neg2 b6) (neg2 b69)
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  have b29 : ¬ v 29 := u4x3 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b26)
  have b508 : v 508 := u16x0 (d14045 v h) b29 b10 b7 b36 b25 (neg2 b92) b28 b4 b3 (neg2 b94) (neg2 b378) b475 b476 b33 b60
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b72 : v 72 := u2x0 h.g8.c732 (neg2 b63)
  have b74 : v 74 := u2x0 h.g11.c1008 (neg2 b63)
  exact u10x10 (d13779 v h) b81 b29 (neg2 b27) b263 b88 b10 (neg2 b74) (neg2 b72) b253 (neg2 b6)

theorem d14047 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ v 508 ∨ v 1 ∨ ¬ v 7 ∨ v 25 ∨ v 579 ∨ v 3 ∨ ¬ v 94 ∨ v 475 ∨ ¬ v 8 ∨ v 476 ∨ v 33 ∨ v 118 ∨ v 108 ∨ ¬ v 6 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b108 : ¬ v 108 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b28 : ¬ v 28 := u4x3 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b27)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b9 : ¬ v 9 := u4x1 h.g0.c19 (neg2 b7) (neg2 b8) (neg2 b10)
  have b29 : ¬ v 29 := u4x3 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b27)
  have b74 : v 74 := u5x0 (d14022 v h) b9 b1 b33 (neg2 b84)
  have b98 : ¬ v 98 := u5x0 (d10004 v h) b9 b243 b242 b241
  have b58 : ¬ v 58 := u6x0 (d14030 v h) b9 b1 b508 b33 (neg2 b84)
  have b109 : ¬ v 109 := u2x0 h.g7.c653 b98
  have b119 : ¬ v 119 := u2x0 h.g8.c681 b98
  have b65 : ¬ v 65 := u9x7 (d7688 v h) b98 b3 b118 b108 b58 (neg2 b6) b25 (neg2 b27)
  have b117 : v 117 := u6x3 (d9793 v h) b58 (neg2 b74) b119 b25 b118
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b30 : v 30 := u2x1 h.g7.c677 (neg2 b117)
  have b63 : v 63 := u9x6 (d5713 v h) b507 (neg2 b94) b579 b475 b580 b476 b28 b29
  have b12 : ¬ v 12 := u4x1 h.g2.c212 (neg2 b6) (neg2 b27) (neg2 b30)
  have b72 : v 72 := u2x0 h.g8.c732 (neg2 b63)
  have b107 : ¬ v 107 := u2x0 h.g7.c649 b12
  exact u6x6 (d9784 v h) b58 (neg2 b72) b109 b108 b3 b107

theorem d14048 (v : Nat → Prop) (h : Inputs v) : ¬ v 576 ∨ v 35 ∨ ¬ v 34 ∨ v 508 ∨ v 1 ∨ v 328 ∨ v 280 ∨ ¬ v 102 ∨ v 279 ∨ v 327 ∨ v 25 ∨ ¬ v 26 ∨ v 443 ∨ v 444 ∨ v 19 ∨ ¬ v 18 ∨ v 91 ∨ ¬ v 17 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b576 : v 576 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b279 : ¬ v 279 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b327 : ¬ v 327 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b61 : ¬ v 61 := u3x1 h.g35.c3060 (neg2 b576) b19
  have b74 : v 74 := u2x0 h.g11.c1010 (neg2 b65)
  have b75 : v 75 := u2x0 h.g13.c1148 (neg2 b65)
  have b58 : ¬ v 58 := u8x1 (d13953 v h) b1 (neg2 b65) b328 b280 b279 b327 (neg2 b84)
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b30 : ¬ v 30 := u9x1 (d12817 v h) (neg2 b34) b58 (neg2 b17) (neg2 b26) b123 (neg2 b18) b124 (neg2 b75)
  have b117 : ¬ v 117 := u2x0 h.g7.c677 b30
  have b119 : v 119 := u6x2 (d9793 v h) b58 (neg2 b74) b117 b25 b118
  have b32 : v 32 := u2x1 h.g8.c683 (neg2 b119)
  have b24 : ¬ v 24 := u4x1 h.g3.c321 (neg2 b18) (neg2 b26) (neg2 b32)
  have b40 : ¬ v 40 := u4x3 h.g5.c433 (neg2 b26) (neg2 b32) (neg2 b34)
  have b66 : ¬ v 66 := u3x1 h.g35.c3064 (neg2 b576) b24
  have b612 : v 612 := u8x3 (d4989 v h) (neg2 b102) b35 b40 b508 b443 (neg2 b377) b444
  exact u2x2 h.g39.c3435 (neg2 b612) b66

theorem d14049 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 508 ∨ v 21 ∨ v 1 ∨ v 328 ∨ v 280 ∨ ¬ v 102 ∨ v 279 ∨ v 327 ∨ v 25 ∨ ¬ v 26 ∨ v 443 ∨ v 444 ∨ v 19 ∨ ¬ v 27 ∨ ¬ v 18 ∨ v 507 ∨ v 5 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b279 : ¬ v 279 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b327 : ¬ v 327 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b35 : ¬ v 35 := u4x3 h.g5.c428 (neg2 b26) (neg2 b27) (neg2 b34)
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b576 : ¬ v 576 := u19x0 (d14048 v h) b35 (neg2 b34) b508 b1 b328 b280 (neg2 b102) b279 b327 b25 (neg2 b26) b443 b444 b19 (neg2 b18) b91 (neg2 b17) (neg2 b84)
  have b575 : v 575 := u9x0 (d13753 v h) b21 b508 b576 b19 b443 b444 b507 (neg2 b93)
  have b58 : ¬ v 58 := u2x1 h.g34.c3042 (neg2 b575)
  have b83 : ¬ v 83 := u2x1 h.g34.c3048 (neg2 b575)
  have b287 : ¬ v 287 := u3x0 (d11561 v h) (neg2 b376) (neg2 b575)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b336 : ¬ v 336 := u3x0 h.g20.c1760 (neg2 b57) b5
  have b335 : ¬ v 335 := u7x4 (d10079 v h) b5 (neg2 b84) b340 b337 b339 b336
  exact u4x4 (d10342 v h) b335 b445 b443 b444

theorem d14050 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ ¬ v 7 ∨ v 36 ∨ v 579 ∨ ¬ v 20 ∨ ¬ v 94 ∨ ¬ v 18 ∨ v 476 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b1 : ¬ v 1 := u4x0 h.g0.c31 (neg2 b7) (neg2 b17) (neg2 b20)
  have b2 : ¬ v 2 := u4x0 h.g0.c37 (neg2 b7) (neg2 b18) (neg2 b20)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b8 : v 8 := u6x0 (d14037 v h) b476 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b3 : ¬ v 3 := u4x0 h.g2.c171 (neg2 b8) (neg2 b17) (neg2 b20)
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b279 : ¬ v 279 := u3x0 h.g15.c1321 (neg2 b92) b3
  have b327 : ¬ v 327 := u3x0 h.g19.c1693 (neg2 b92) b3
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b25 : ¬ v 25 := u4x2 (d9475 v h) (neg2 b17) (neg2 b138) (neg2 b94)
  have b26 : v 26 := u3x2 h.g9.c770 (neg2 b138) (neg2 b94)
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b443 : ¬ v 443 := u3x1 (d10454 v h) b411 (neg2 b138)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b444 : ¬ v 444 := u4x0 (d13658 v h) (neg2 b138) b411 b60
  have b571 : ¬ v 571 := u2x0 (d8450 v h) b3
  have b19 : ¬ v 19 := u4x2 h.g2.c182 (neg2 b6) (neg2 b8) (neg2 b20)
  have b4 : ¬ v 4 := u4x0 h.g2.c177 (neg2 b8) (neg2 b18) (neg2 b20)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b263 : ¬ v 263 := u2x0 h.g14.c1245 (neg2 b94)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b475 : ¬ v 475 := u4x0 (d13466 v h) (neg2 b17) (neg2 b18) (neg2 b376)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b5 : ¬ v 5 := u4x0 (d13879 v h) (neg2 b6) (neg2 b17) (neg2 b69)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b108 : ¬ v 108 := u2x0 h.g7.c650 b91
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b508 : ¬ v 508 := u12x0 (d13757 v h) b88 (neg2 b26) (neg2 b27) b263 b21 (neg2 b8) b253 (neg2 b18) (neg2 b20) (neg2 b6) b258
  have b323 : ¬ v 323 := u6x0 (d13844 v h) b508 b36 b25 b476 b33
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b10 : ¬ v 10 := u16x0 (d14047 v h) b508 b1 (neg2 b7) b25 b579 b3 (neg2 b94) b475 (neg2 b8) b476 b33 b118 b108 (neg2 b6) (neg2 b69)
  have b34 : ¬ v 34 := u20x0 (d14049 v h) b508 b21 b1 b328 b280 (neg2 b102) b279 b327 b25 (neg2 b26) b443 b444 b19 (neg2 b27) (neg2 b18) b507 b5 (neg2 b17) (neg2 b69)
  have b63 : v 63 := u9x0 (d13744 v h) b21 b33 b34 b443 b444 (neg2 b18) (neg2 b17) (neg2 b376)
  have b347 : ¬ v 347 := u11x0 (d13772 v h) b33 b34 b10 b4 (neg2 b92) b571 b411 (neg2 b18) (neg2 b17) b60
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b575 : v 575 := u9x0 (d13753 v h) b21 b508 b576 b19 b443 b444 b507 (neg2 b93)
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b377 : ¬ v 377 := u3x1 h.g34.c3051 (neg2 b575) b19
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b59 : ¬ v 59 := u3x2 (d11995 v h) b377 b10
  exact u5x5 (d9714 v h) b59 (neg2 b376) b385 b386 b2

theorem d14051 (v : Nat → Prop) (h : Inputs v) : v 508 ∨ v 29 ∨ v 10 ∨ v 9 ∨ v 1 ∨ v 2 ∨ v 36 ∨ v 25 ∨ v 28 ∨ v 4 ∨ v 3 ∨ ¬ v 94 ∨ v 475 ∨ v 476 ∨ v 33 ∨ v 118 ∨ v 108 ∨ ¬ v 6 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : ¬ v 508 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b108 : ¬ v 108 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b98 : ¬ v 98 := u5x0 (d10004 v h) b9 b243 b242 b241
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b571 : ¬ v 571 := u2x0 (d8450 v h) b3
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b323 : ¬ v 323 := u6x0 (d13844 v h) b508 b36 b25 b476 b33
  have b58 : ¬ v 58 := u6x0 (d14030 v h) b9 b1 b508 b33 (neg2 b84)
  have b59 : ¬ v 59 := u14x0 (d13767 v h) b508 b29 b28 b25 (neg2 b94) b10 b4 (neg2 b92) b3 b476 b475 b507 b60
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b65 : ¬ v 65 := u9x7 (d7688 v h) b98 b3 b118 b108 b58 (neg2 b6) b25 (neg2 b27)
  have b385 : v 385 := u5x2 (d9714 v h) b59 (neg2 b376) b386 b2
  have b572 : ¬ v 572 := u2x0 h.g34.c3015 b65
  have b275 : v 275 := u2x1 h.g23.c2076 (neg2 b385)
  have b347 : ¬ v 347 := u8x0 (d13685 v h) b10 b4 b572 (neg2 b92) b571 b411 b60
  have b509 : ¬ v 509 := u3x0 h.g29.c2561 (neg2 b275) b33
  exact u4x4 (d10119 v h) b347 b509 b508 b507

theorem d14052 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ ¬ v 378 ∨ ¬ v 18 ∨ v 476 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b475 : ¬ v 475 := u4x0 (d13466 v h) (neg2 b17) (neg2 b18) (neg2 b376)
  have b8 : v 8 := u6x0 (d14037 v h) b476 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b5 : ¬ v 5 := u4x0 (d13879 v h) (neg2 b6) (neg2 b17) (neg2 b69)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b108 : ¬ v 108 := u2x0 h.g7.c650 b91
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b263 : ¬ v 263 := u2x0 h.g14.c1245 (neg2 b94)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b3 : ¬ v 3 := u4x0 h.g2.c171 (neg2 b8) (neg2 b17) (neg2 b20)
  have b4 : ¬ v 4 := u4x0 h.g2.c177 (neg2 b8) (neg2 b18) (neg2 b20)
  have b28 : ¬ v 28 := u4x3 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b27)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b579 : ¬ v 579 := u3x0 h.g35.c3093 (neg2 b378) b28
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b26 : v 26 := u3x2 h.g9.c770 (neg2 b138) (neg2 b94)
  have b25 : ¬ v 25 := u4x2 (d9475 v h) (neg2 b17) (neg2 b138) (neg2 b94)
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b36 : ¬ v 36 := u8x0 (d14041 v h) (neg2 b208) (neg2 b18) b476 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b7 : v 7 := u16x0 (d14046 v h) b36 b25 b297 b3 b345 (neg2 b20) (neg2 b94) (neg2 b378) b475 (neg2 b18) (neg2 b8) b476 b33 (neg2 b6) (neg2 b69)
  have b2 : ¬ v 2 := u4x0 h.g0.c37 (neg2 b7) (neg2 b18) (neg2 b20)
  have b1 : ¬ v 1 := u4x0 h.g0.c31 (neg2 b7) (neg2 b17) (neg2 b20)
  have b21 : v 21 := u12x0 (d14050 v h) (neg2 b7) b36 b579 (neg2 b20) (neg2 b94) (neg2 b18) b476 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  have b29 : ¬ v 29 := u4x3 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b26)
  have b74 : v 74 := u5x0 (d14022 v h) b9 b1 b33 (neg2 b84)
  have b508 : v 508 := u19x0 (d14051 v h) b29 b10 b9 b1 b2 b36 b25 b28 b4 b3 (neg2 b94) b475 b476 b33 b118 b108 (neg2 b6) (neg2 b69)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b72 : v 72 := u2x0 h.g8.c732 (neg2 b63)
  exact u10x10 (d13779 v h) b81 b29 (neg2 b27) b263 b88 b10 (neg2 b74) (neg2 b72) b253 (neg2 b6)

theorem d14054 (v : Nat → Prop) (h : Inputs v) : v 1 ∨ v 2 ∨ v 19 ∨ ¬ v 3 ∨ v 21 ∨ v 7 ∨ v 20 ∨ v 508 ∨ ¬ v 378 ∨ v 475 ∨ v 539 ∨ v 476 ∨ v 5 ∨ ¬ v 6 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : ¬ v 1 := fun z => rejected (Or.inl z)
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b62 : ¬ v 62 := u8x6 (d9531 v h) b20 (neg2 b93) b575 b476 b475 b19 b443
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b444 : v 444 := u13x1 (d13644 v h) b7 b62 b21 b2 b1 b19 (neg2 b3) b508 b539 b20 (neg2 b6) (neg2 b69)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b373 : ¬ v 373 := u3x0 h.g23.c2050 (neg2 b61) b5
  have b540 : ¬ v 540 := u3x0 h.g31.c2681 (neg2 b61) b5
  exact u8x8 (d12363 v h) b1 b475 b7 b540 b373 b476 (neg2 b378) (neg2 b84)

theorem d14055 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ ¬ v 1 ∨ ¬ v 138 ∨ v 27 ∨ v 7 ∨ v 20 ∨ v 189 ∨ v 5 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b411 : v 411 := u4x2 (d13658 v h) (neg2 b444) (neg2 b138) b60
  have b57 : v 57 := u2x0 h.g7.c592 (neg2 b61)
  have b178 : v 178 := u6x5 (d9832 v h) b79 (neg2 b57) b179 b177 b5
  have b80 : ¬ v 80 := u2x1 h.g24.c2162 (neg2 b411)
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  exact u11x11 (d13939 v h) b27 (neg2 b13) b79 (neg2 b57) b80 (neg2 b1) b20 b7 b189 (neg2 b17) (neg2 b69)

theorem d14056 (v : Nat → Prop) (h : Inputs v) : v 444 ∨ v 27 ∨ v 19 ∨ ¬ v 3 ∨ v 21 ∨ v 443 ∨ v 575 ∨ v 20 ∨ v 475 ∨ v 476 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 93 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : ¬ v 444 := fun z => rejected (Or.inl z)
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b63 : ¬ v 63 := u9x0 (d13890 v h) b21 b443 b575 b20 b19 b475 b476 (neg2 b93)
  have b62 : ¬ v 62 := u8x6 (d9531 v h) b20 (neg2 b93) b575 b476 b475 b19 b443
  have b61 : ¬ v 61 := u9x1 (d6513 v h) b19 b444 b443 b575 b20 b475 (neg2 b93) b476
  have b377 : ¬ v 377 := u11x2 (d13480 v h) b27 b33 b63 b444 b62 b443 b21 b20 (neg2 b3) (neg2 b6)
  exact u2x2 h.g26.c2275 b377 b61

theorem d14057 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 3 ∨ v 21 ∨ v 7 ∨ v 20 ∨ ¬ v 378 ∨ ¬ v 18 ∨ v 476 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b208 : ¬ v 208 := u8x0 (d14052 v h) (neg2 b378) (neg2 b18) b476 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b475 : ¬ v 475 := u4x0 (d13466 v h) (neg2 b17) (neg2 b18) (neg2 b376)
  have b5 : ¬ v 5 := u4x0 (d13879 v h) (neg2 b6) (neg2 b17) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b444 : v 444 := u13x0 (d14056 v h) b27 b19 (neg2 b3) b21 b443 b575 b20 b475 b476 b33 (neg2 b6) (neg2 b93)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b373 : ¬ v 373 := u3x0 h.g23.c2050 (neg2 b61) b5
  have b540 : ¬ v 540 := u3x0 h.g31.c2681 (neg2 b61) b5
  have b1 : v 1 := u8x0 (d12363 v h) b475 b7 b540 b373 b476 (neg2 b378) (neg2 b84)
  have b2 : ¬ v 2 := u4x1 h.g0.c29 (neg2 b1) (neg2 b17) (neg2 b18)
  have b138 : ¬ v 138 := u10x2 (d14055 v h) (neg2 b444) (neg2 b1) b27 b7 b20 b189 b5 (neg2 b17) (neg2 b69)
  exact u4x4 (d11432 v h) b2 b138 (neg2 b84) b136

theorem d14058 (v : Nat → Prop) (h : Inputs v) : v 1 ∨ ¬ v 3 ∨ v 21 ∨ v 7 ∨ v 20 ∨ ¬ v 378 ∨ ¬ v 18 ∨ v 476 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : ¬ v 1 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b475 : ¬ v 475 := u4x0 (d13466 v h) (neg2 b17) (neg2 b18) (neg2 b376)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b62 : ¬ v 62 := u8x6 (d9531 v h) b20 (neg2 b93) b575 b476 b475 b19 b443
  have b547 : ¬ v 547 := u3x0 h.g31.c2755 (neg2 b378) b20
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : ¬ v 208 := u8x0 (d14052 v h) (neg2 b378) (neg2 b18) b476 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b8 : v 8 := u6x0 (d14037 v h) b476 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b508 : ¬ v 508 := u6x2 (d10511 v h) b476 b475 b208 b207 b206
  have b539 : ¬ v 539 := u4x0 (d11399 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b5 : ¬ v 5 := u4x0 (d13879 v h) (neg2 b6) (neg2 b17) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b2 : v 2 := u15x1 (d14054 v h) b1 b19 (neg2 b3) b21 b7 b20 b508 (neg2 b378) b475 b539 b476 b5 (neg2 b6) (neg2 b69)
  have b444 : v 444 := u18x12 (d13931 v h) b19 b35 b62 b547 b575 b20 (neg2 b2) b21 b7 b194 b508 b443 (neg2 b18) b476 b33 (neg2 b17) (neg2 b69)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b373 : ¬ v 373 := u3x0 h.g23.c2050 (neg2 b61) b5
  have b540 : ¬ v 540 := u3x0 h.g31.c2681 (neg2 b61) b5
  exact u8x8 (d12363 v h) b1 b475 b7 b540 b373 b476 (neg2 b378) (neg2 b84)

theorem d14059 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 21 ∨ v 7 ∨ v 20 ∨ ¬ v 378 ∨ ¬ v 18 ∨ v 476 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b8 : v 8 := u6x0 (d14037 v h) b476 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : ¬ v 208 := u8x0 (d14052 v h) (neg2 b378) (neg2 b18) b476 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b475 : ¬ v 475 := u4x0 (d13466 v h) (neg2 b17) (neg2 b18) (neg2 b376)
  have b508 : ¬ v 508 := u6x2 (d10511 v h) b476 b475 b208 b207 b206
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b63 : ¬ v 63 := u9x0 (d13890 v h) b21 b443 b575 b20 b19 b475 b476 (neg2 b93)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b27 : v 27 := u12x0 (d14057 v h) (neg2 b3) b21 b7 b20 (neg2 b378) (neg2 b18) b476 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b28 : ¬ v 28 := u4x3 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b27)
  have b10 : ¬ v 10 := u4x1 h.g2.c211 (neg2 b6) (neg2 b27) (neg2 b29)
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b1 : v 1 := u12x0 (d14058 v h) (neg2 b3) b21 b7 b20 (neg2 b378) (neg2 b18) b476 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b2 : ¬ v 2 := u4x1 h.g0.c29 (neg2 b1) (neg2 b17) (neg2 b18)
  have b138 : v 138 := u4x1 (d11432 v h) b2 (neg2 b84) b136
  have b444 : ¬ v 444 := u4x0 (d13658 v h) (neg2 b138) b411 b60
  have b57 : v 57 := u13x0 (d13942 v h) b20 b21 (neg2 b378) b208 (neg2 b138) b411 (neg2 b18) b476 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b34 : v 34 := u13x0 (d13949 v h) b575 b20 b21 b508 (neg2 b138) b411 (neg2 b18) b476 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b576 : v 576 := u8x4 (d6887 v h) (neg2 b378) (neg2 b93) b475 b444 b476 b19 b20
  have b61 : ¬ v 61 := u9x1 (d6513 v h) b19 b444 b443 b575 b20 b475 (neg2 b93) b476
  have b342 : ¬ v 342 := u3x0 h.g20.c1805 (neg2 b57) b7
  have b294 : ¬ v 294 := u3x0 h.g16.c1433 (neg2 b57) b7
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b80 : ¬ v 80 := u12x3 (d13836 v h) b28 b297 b345 b342 b294 b476 b475 b346 b298 b7 (neg2 b84)
  have b72 : v 72 := u2x0 h.g8.c734 (neg2 b65)
  have b73 : v 73 := u2x0 h.g10.c872 (neg2 b65)
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b40 : ¬ v 40 := u4x3 h.g4.c349 (neg2 b18) (neg2 b24) (neg2 b34)
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b612 : v 612 := u8x3 (d4989 v h) (neg2 b102) b35 b40 b508 b443 (neg2 b377) b444
  have b81 : v 81 := u6x0 (d9884 v h) (neg2 b72) b254 b10 b252 b253
  exact u2x2 h.g39.c3436 (neg2 b612) (neg2 b81)

theorem d14060 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 27 ∨ v 21 ∨ v 7 ∨ v 20 ∨ ¬ v 378 ∨ ¬ v 18 ∨ v 476 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b5 : ¬ v 5 := u4x0 (d13879 v h) (neg2 b6) (neg2 b17) (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b3 : ¬ v 3 := u11x0 (d14059 v h) b21 b7 b20 (neg2 b378) (neg2 b18) b476 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b339 : ¬ v 339 := u4x0 (d11567 v h) (neg2 b138) (neg2 b173) (neg2 b18)
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b444 : ¬ v 444 := u4x0 (d13658 v h) (neg2 b138) b411 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b208 : ¬ v 208 := u8x0 (d14052 v h) (neg2 b378) (neg2 b18) b476 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b57 : v 57 := u13x0 (d13942 v h) b20 b21 (neg2 b378) b208 (neg2 b138) b411 (neg2 b18) b476 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b80 : ¬ v 80 := u10x1 (d13930 v h) b27 (neg2 b57) (neg2 b101) b443 b444 b291 b339 b5 (neg2 b84)
  have b336 : ¬ v 336 := u3x0 h.g20.c1760 (neg2 b57) b5
  have b288 : ¬ v 288 := u3x0 h.g16.c1388 (neg2 b57) b5
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b475 : ¬ v 475 := u4x0 (d13466 v h) (neg2 b17) (neg2 b18) (neg2 b376)
  have b508 : ¬ v 508 := u6x2 (d10511 v h) b476 b475 b208 b207 b206
  have b34 : v 34 := u13x0 (d13949 v h) b575 b20 b21 b508 (neg2 b138) b411 (neg2 b18) b476 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b547 : ¬ v 547 := u3x0 h.g31.c2755 (neg2 b378) b20
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b8 : v 8 := u6x0 (d14037 v h) b476 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b539 : ¬ v 539 := u4x0 (d11399 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b62 : ¬ v 62 := u8x6 (d9531 v h) b20 (neg2 b93) b575 b476 b475 b19 b443
  have b576 : v 576 := u8x4 (d6887 v h) (neg2 b378) (neg2 b93) b475 b444 b476 b19 b20
  have b61 : ¬ v 61 := u9x1 (d6513 v h) b19 b444 b443 b575 b20 b475 (neg2 b93) b476
  have b2 : ¬ v 2 := u18x6 (d13931 v h) b19 b35 b62 b547 b575 b20 b21 b7 b194 b508 b443 b444 (neg2 b18) b476 b33 (neg2 b17) (neg2 b69)
  have b79 : ¬ v 79 := u2x1 h.g35.c3057 (neg2 b576)
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b347 : ¬ v 347 := u13x0 (d13663 v h) b35 b7 b19 b2 b21 b476 (neg2 b378) b3 b508 b539 b20 (neg2 b69)
  have b178 : v 178 := u6x5 (d9832 v h) b79 (neg2 b57) b179 b177 b5
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b612 : v 612 := u23x2 (d13951 v h) b27 b80 (neg2 b13) (neg2 b377) (neg2 b576) b19 (neg2 b34) b336 b288 b547 b20 (neg2 b29) b508 (neg2 b101) b3 b475 (neg2 b18) b476 b33 b5 (neg2 b6) (neg2 b69)
  have b445 : ¬ v 445 := u3x0 h.g26.c2312 (neg2 b299) b21
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b59 : ¬ v 59 := u3x1 h.g39.c3437 (neg2 b612) b33
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b390 : v 390 := u5x2 (d9716 v h) b59 (neg2 b377) b5 b389
  exact u2x2 h.g23.c2091 (neg2 b390) (neg2 b335)

theorem d14062 (v : Nat → Prop) (h : Inputs v) : v 73 ∨ v 607 ∨ v 28 ∨ v 24 ∨ v 575 ∨ v 20 ∨ ¬ v 101 ∨ v 475 ∨ v 476 ∨ ¬ v 93 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : ¬ v 73 := fun z => rejected (Or.inl z)
  have b607 : ¬ v 607 := fun z => rejected (Or.inr (Or.inl z))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b79 : v 79 := u2x1 h.g10.c865 b73
  have b66 : ¬ v 66 := u2x1 h.g10.c873 b73
  have b576 : ¬ v 576 := u2x0 h.g35.c3057 (neg2 b79)
  have b608 : ¬ v 608 := u2x0 h.g38.c3394 b66
  exact u11x11 (d6116 v h) b24 b475 b607 b28 b575 b20 (neg2 b101) (neg2 b93) b576 b476 b608

theorem d14063 (v : Nat → Prop) (h : Inputs v) : ¬ v 73 ∨ v 259 ∨ v 224 ∨ v 80 ∨ v 27 ∨ v 336 ∨ v 288 ∨ v 444 ∨ v 291 ∨ v 339 ∨ v 21 ∨ v 443 ∨ v 20 ∨ v 35 ∨ ¬ v 101 ∨ v 257 ∨ ¬ v 93 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b259 : ¬ v 259 := fun z => rejected (Or.inr (Or.inl z))
  have b224 : ¬ v 224 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b336 : ¬ v 336 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b288 : ¬ v 288 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b257 : ¬ v 257 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b222 : v 222 := u6x5 (d9864 v h) b80 (neg2 b73) b224 b223 b20
  have b81 : v 81 := u6x0 (d9888 v h) (neg2 b73) b259 b21 b257 b258
  have b87 : v 87 := u2x1 h.g12.c1089 (neg2 b222)
  have b337 : ¬ v 337 := u3x0 h.g20.c1772 (neg2 b81) b35
  have b289 : ¬ v 289 := u3x0 h.g16.c1400 (neg2 b81) b35
  exact u11x11 (d6381 v h) (neg2 b87) (neg2 b101) b444 b339 b291 b289 b337 b443 b336 b288 b27

theorem d14064 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 57 ∨ v 7 ∨ v 297 ∨ v 345 ∨ v 20 ∨ v 346 ∨ v 298 ∨ v 475 ∨ v 476 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b297 : ¬ v 297 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b346 : ¬ v 346 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b298 : ¬ v 298 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b294 : ¬ v 294 := u3x0 h.g16.c1433 (neg2 b57) b7
  have b342 : ¬ v 342 := u3x0 h.g20.c1805 (neg2 b57) b7
  have b295 : ¬ v 295 := u3x0 h.g16.c1443 (neg2 b79) b20
  have b343 : ¬ v 343 := u3x0 h.g20.c1815 (neg2 b79) b20
  exact u12x12 (d13790 v h) b7 b345 b297 b476 b346 b298 b343 b342 b295 b294 b475 (neg2 b84)

theorem d14065 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 21 ∨ v 7 ∨ v 20 ∨ ¬ v 378 ∨ ¬ v 18 ∨ v 476 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b3 : ¬ v 3 := u11x0 (d14059 v h) b21 b7 b20 (neg2 b378) (neg2 b18) b476 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b208 : ¬ v 208 := u8x0 (d14052 v h) (neg2 b378) (neg2 b18) b476 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b57 : v 57 := u13x0 (d13942 v h) b20 b21 (neg2 b378) b208 (neg2 b138) b411 (neg2 b18) b476 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b5 : ¬ v 5 := u4x0 (d13879 v h) (neg2 b6) (neg2 b17) (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b475 : ¬ v 475 := u4x0 (d13466 v h) (neg2 b17) (neg2 b18) (neg2 b376)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b79 : ¬ v 79 := u11x0 (d14064 v h) (neg2 b57) b7 b297 b345 b20 b346 b298 b475 b476 (neg2 b84)
  have b178 : v 178 := u6x5 (d9832 v h) b79 (neg2 b57) b179 b177 b5
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b336 : ¬ v 336 := u3x0 h.g20.c1760 (neg2 b57) b5
  have b288 : ¬ v 288 := u3x0 h.g16.c1388 (neg2 b57) b5
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b508 : ¬ v 508 := u6x2 (d10511 v h) b476 b475 b208 b207 b206
  have b34 : v 34 := u13x0 (d13949 v h) b575 b20 b21 b508 (neg2 b138) b411 (neg2 b18) b476 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b444 : ¬ v 444 := u4x0 (d13658 v h) (neg2 b138) b411 b60
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  have b339 : ¬ v 339 := u4x0 (d11567 v h) (neg2 b138) (neg2 b173) (neg2 b18)
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b539 : ¬ v 539 := u4x0 (d11399 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b80 : ¬ v 80 := u10x1 (d13930 v h) b27 (neg2 b57) (neg2 b101) b443 b444 b291 b339 b5 (neg2 b84)
  have b19 : v 19 := u12x0 (d14060 v h) b27 b21 b7 b20 (neg2 b378) (neg2 b18) b476 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b1 : ¬ v 1 := u11x5 (d13939 v h) b27 (neg2 b13) b79 (neg2 b57) b80 b20 b7 b189 (neg2 b17) (neg2 b69)
  have b2 : ¬ v 2 := u20x8 (d13925 v h) (neg2 b34) (neg2 b19) b27 b80 b20 b336 b288 (neg2 b57) b21 b7 (neg2 b101) (neg2 b102) b443 b444 b291 b339 (neg2 b18) b257 (neg2 b69)
  exact u13x13 (d13669 v h) b7 b1 (neg2 b19) b2 b21 b476 (neg2 b378) b3 b508 b539 b20 (neg2 b6) (neg2 b69)

theorem d14066 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 1 ∨ v 21 ∨ v 7 ∨ v 20 ∨ ¬ v 378 ∨ ¬ v 18 ∨ v 476 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b475 : ¬ v 475 := u4x0 (d13466 v h) (neg2 b17) (neg2 b18) (neg2 b376)
  have b58 : ¬ v 58 := u7x0 (d13827 v h) (neg2 b378) b476 b475 b7 b1 (neg2 b84)
  have b3 : ¬ v 3 := u11x0 (d14059 v h) b21 b7 b20 (neg2 b378) (neg2 b18) b476 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b208 : ¬ v 208 := u8x0 (d14052 v h) (neg2 b378) (neg2 b18) b476 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b57 : v 57 := u13x0 (d13942 v h) b20 b21 (neg2 b378) b208 (neg2 b138) b411 (neg2 b18) b476 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b342 : ¬ v 342 := u3x0 h.g20.c1805 (neg2 b57) b7
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b294 : ¬ v 294 := u3x0 h.g16.c1433 (neg2 b57) b7
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b8 : v 8 := u6x0 (d14037 v h) b476 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b27 : v 27 := u11x0 (d14065 v h) b21 b7 b20 (neg2 b378) (neg2 b18) b476 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b28 : ¬ v 28 := u4x3 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b27)
  have b80 : ¬ v 80 := u12x3 (d13836 v h) b28 b297 b345 b342 b294 b476 b475 b346 b298 b7 (neg2 b84)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b10 : ¬ v 10 := u4x1 h.g2.c211 (neg2 b6) (neg2 b27) (neg2 b29)
  have b444 : ¬ v 444 := u4x0 (d13658 v h) (neg2 b138) b411 b60
  have b571 : ¬ v 571 := u2x0 (d8450 v h) b3
  have b98 : ¬ v 98 := u5x0 (d10323 v h) b7 b208 b207 b206
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b508 : ¬ v 508 := u6x2 (d10511 v h) b476 b475 b208 b207 b206
  have b539 : ¬ v 539 := u4x0 (d11399 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b5 : ¬ v 5 := u4x0 (d13879 v h) (neg2 b6) (neg2 b17) (neg2 b69)
  have b61 : ¬ v 61 := u9x1 (d6513 v h) b19 b444 b443 b575 b20 b475 (neg2 b93) b476
  have b2 : ¬ v 2 := u18x6 (d13928 v h) b19 (neg2 b27) b80 b575 b20 b58 b21 b98 b7 b508 b3 (neg2 b18) b476 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b347 : ¬ v 347 := u13x0 (d13663 v h) b35 b7 b19 b2 b21 b476 (neg2 b378) b3 b508 b539 b20 (neg2 b69)
  have b445 : ¬ v 445 := u10x0 (d13667 v h) b7 b1 b2 b476 (neg2 b378) b3 b539 b20 (neg2 b69)
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b390 : ¬ v 390 := u2x0 h.g23.c2091 (neg2 b335)
  have b59 : ¬ v 59 := u9x8 (d12027 v h) (neg2 b299) b3 b571 b443 b444 b445 b137 b10
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  exact u5x5 (d9716 v h) b59 (neg2 b377) b390 b5 b389

theorem d14067 (v : Nat → Prop) (h : Inputs v) : v 1 ∨ v 21 ∨ v 7 ∨ v 20 ∨ ¬ v 378 ∨ ¬ v 18 ∨ v 476 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : ¬ v 1 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b3 : ¬ v 3 := u11x0 (d14059 v h) b21 b7 b20 (neg2 b378) (neg2 b18) b476 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b208 : ¬ v 208 := u8x0 (d14052 v h) (neg2 b378) (neg2 b18) b476 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b57 : v 57 := u13x0 (d13942 v h) b20 b21 (neg2 b378) b208 (neg2 b138) b411 (neg2 b18) b476 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b342 : ¬ v 342 := u3x0 h.g20.c1805 (neg2 b57) b7
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b475 : ¬ v 475 := u4x0 (d13466 v h) (neg2 b17) (neg2 b18) (neg2 b376)
  have b294 : ¬ v 294 := u3x0 h.g16.c1433 (neg2 b57) b7
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b8 : v 8 := u6x0 (d14037 v h) b476 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b27 : v 27 := u11x0 (d14065 v h) b21 b7 b20 (neg2 b378) (neg2 b18) b476 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b28 : ¬ v 28 := u4x3 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b27)
  have b80 : ¬ v 80 := u12x3 (d13836 v h) b28 b297 b345 b342 b294 b476 b475 b346 b298 b7 (neg2 b84)
  have b79 : ¬ v 79 := u11x0 (d14064 v h) (neg2 b57) b7 b297 b345 b20 b346 b298 b475 b476 (neg2 b84)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b508 : ¬ v 508 := u6x2 (d10511 v h) b476 b475 b208 b207 b206
  have b539 : ¬ v 539 := u4x0 (d11399 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b19 : v 19 := u12x0 (d14066 v h) b1 b21 b7 b20 (neg2 b378) (neg2 b18) b476 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b94 : ¬ v 94 := u5x0 (d13677 v h) (neg2 b19) (neg2 b138) (neg2 b18) (neg2 b173)
  have b25 : ¬ v 25 := u4x2 h.g3.c310 (neg2 b17) (neg2 b19) (neg2 b27)
  have b2 : v 2 := u13x3 (d13669 v h) b7 b1 (neg2 b19) b21 b476 (neg2 b378) b3 b508 b539 b20 (neg2 b6) (neg2 b69)
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b222 : v 222 := u10x7 (d13556 v h) b94 b7 b20 (neg2 b73) (neg2 b57) b80 (neg2 b18) (neg2 b2) b212
  exact u2x2 h.g12.c1089 (neg2 b222) b87

theorem d14068 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 2 ∨ v 10 ∨ v 3 ∨ v 21 ∨ v 7 ∨ v 20 ∨ v 35 ∨ v 508 ∨ ¬ v 378 ∨ v 475 ∨ v 539 ∨ v 476 ∨ v 33 ∨ v 5 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b444 : ¬ v 444 := u4x0 (d13658 v h) (neg2 b138) b411 b60
  have b571 : ¬ v 571 := u2x0 (d8450 v h) b3
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b61 : ¬ v 61 := u9x1 (d6513 v h) b19 b444 b443 b575 b20 b475 (neg2 b93) b476
  have b347 : ¬ v 347 := u13x0 (d13663 v h) b35 b7 b19 b2 b21 b476 (neg2 b378) b3 b508 b539 b20 (neg2 b69)
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b445 : ¬ v 445 := u3x0 h.g26.c2312 (neg2 b299) b21
  have b59 : ¬ v 59 := u9x8 (d12027 v h) (neg2 b299) b3 b571 b443 b444 b445 b137 b10
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b390 : v 390 := u5x2 (d9716 v h) b59 (neg2 b377) b5 b389
  exact u2x2 h.g23.c2091 (neg2 b390) (neg2 b335)

theorem d14069 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 7 ∨ v 20 ∨ ¬ v 378 ∨ ¬ v 18 ∨ v 476 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : ¬ v 208 := u8x0 (d14052 v h) (neg2 b378) (neg2 b18) b476 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b8 : v 8 := u6x0 (d14037 v h) b476 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b475 : ¬ v 475 := u4x0 (d13466 v h) (neg2 b17) (neg2 b18) (neg2 b376)
  have b508 : ¬ v 508 := u6x2 (d10511 v h) b476 b475 b208 b207 b206
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b539 : ¬ v 539 := u4x0 (d11399 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b5 : ¬ v 5 := u4x0 (d13879 v h) (neg2 b6) (neg2 b17) (neg2 b69)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b3 : ¬ v 3 := u11x0 (d14059 v h) b21 b7 b20 (neg2 b378) (neg2 b18) b476 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b57 : v 57 := u13x0 (d13942 v h) b20 b21 (neg2 b378) b208 (neg2 b138) b411 (neg2 b18) b476 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b342 : ¬ v 342 := u3x0 h.g20.c1805 (neg2 b57) b7
  have b294 : ¬ v 294 := u3x0 h.g16.c1433 (neg2 b57) b7
  have b79 : ¬ v 79 := u11x0 (d14064 v h) (neg2 b57) b7 b297 b345 b20 b346 b298 b475 b476 (neg2 b84)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b27 : v 27 := u11x0 (d14065 v h) b21 b7 b20 (neg2 b378) (neg2 b18) b476 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b28 : ¬ v 28 := u4x3 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b27)
  have b10 : ¬ v 10 := u4x1 h.g2.c211 (neg2 b6) (neg2 b27) (neg2 b29)
  have b80 : ¬ v 80 := u12x3 (d13836 v h) b28 b297 b345 b342 b294 b476 b475 b346 b298 b7 (neg2 b84)
  have b1 : v 1 := u11x0 (d14067 v h) b21 b7 b20 (neg2 b378) (neg2 b18) b476 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b2 : ¬ v 2 := u4x1 h.g0.c29 (neg2 b1) (neg2 b17) (neg2 b18)
  have b19 : v 19 := u16x0 (d14068 v h) b2 b10 b3 b21 b7 b20 b35 b508 (neg2 b378) b475 b539 b476 b33 b5 (neg2 b69)
  have b94 : ¬ v 94 := u5x0 (d13677 v h) (neg2 b19) (neg2 b138) (neg2 b18) (neg2 b173)
  have b25 : ¬ v 25 := u4x2 h.g3.c310 (neg2 b17) (neg2 b19) (neg2 b27)
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b214 : v 214 := u6x5 (d9856 v h) b80 (neg2 b57) b7 b213 b212
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b24 : ¬ v 24 := u4x3 h.g0.c35 (neg2 b1) (neg2 b15) (neg2 b17)
  exact u2x2 h.g12.c1097 (neg2 b224) b24

theorem d14070 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 21 ∨ v 443 ∨ v 575 ∨ v 20 ∨ ¬ v 18 ∨ v 476 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b475 : ¬ v 475 := u4x0 (d13466 v h) (neg2 b17) (neg2 b18) (neg2 b376)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b62 : ¬ v 62 := u8x6 (d9531 v h) b20 (neg2 b93) b575 b476 b475 b19 b443
  exact u7x7 (d13635 v h) b62 (neg2 b21) b19 (neg2 b18) b20 (neg2 b17) (neg2 b69)

theorem d14071 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 20 ∨ ¬ v 378 ∨ ¬ v 18 ∨ v 476 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : ¬ v 208 := u8x0 (d14052 v h) (neg2 b378) (neg2 b18) b476 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b475 : ¬ v 475 := u4x0 (d13466 v h) (neg2 b17) (neg2 b18) (neg2 b376)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b21 : v 21 := u10x0 (d14069 v h) b7 b20 (neg2 b378) (neg2 b18) b476 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b19 : v 19 := u9x0 (d14070 v h) (neg2 b21) b443 b575 b20 (neg2 b18) b476 (neg2 b17) (neg2 b69)
  have b3 : ¬ v 3 := u4x0 h.g2.c170 (neg2 b6) (neg2 b17) (neg2 b19)
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b444 : ¬ v 444 := u4x0 (d13658 v h) (neg2 b138) b411 b60
  have b62 : v 62 := u9x2 (d13502 v h) (neg2 b29) b444 b443 (neg2 b21) b20 (neg2 b17) (neg2 b18) (neg2 b376)
  have b294 : ¬ v 294 := u2x0 h.g16.c1428 (neg2 b62)
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b342 : ¬ v 342 := u2x0 h.g20.c1800 (neg2 b62)
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  exact u12x12 (d13790 v h) b7 b345 b297 b476 b346 b298 b343 b342 b295 b294 b475 (neg2 b84)

theorem d14072 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ v 63 ∨ v 1 ∨ ¬ v 7 ∨ ¬ v 102 ∨ v 35 ∨ v 508 ∨ ¬ v 36 ∨ ¬ v 8 ∨ v 33 ∨ v 5 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b373 : ¬ v 373 := u3x0 h.g23.c2050 (neg2 b61) b5
  have b540 : ¬ v 540 := u3x0 h.g31.c2681 (neg2 b61) b5
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b9 : v 9 := u7x2 (d13534 v h) b63 b33 b540 b373 b1 (neg2 b84)
  have b37 : ¬ v 37 := u4x3 h.g1.c103 (neg2 b7) (neg2 b9) (neg2 b36)
  have b10 : ¬ v 10 := u4x3 h.g0.c19 (neg2 b7) (neg2 b9) (neg2 b8)
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b34 : v 34 := u10x4 (d14012 v h) (neg2 b102) (neg2 b379) b508 b612 b37 b10 b411 b507 b60
  have b138 : ¬ v 138 := u4x1 (d13658 v h) (neg2 b444) b411 b60
  have b2 : ¬ v 2 := u4x0 h.g1.c93 (neg2 b7) (neg2 b34) (neg2 b36)
  exact u3x3 (d11352 v h) (neg2 b69) b138 b2

theorem d14073 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 21 ∨ v 20 ∨ ¬ v 378 ∨ ¬ v 18 ∨ v 476 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b7 : v 7 := u9x0 (d14071 v h) b20 (neg2 b378) (neg2 b18) b476 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b547 : ¬ v 547 := u3x0 h.g31.c2755 (neg2 b378) b20
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : ¬ v 208 := u8x0 (d14052 v h) (neg2 b378) (neg2 b18) b476 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b8 : v 8 := u6x0 (d14037 v h) b476 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b475 : ¬ v 475 := u4x0 (d13466 v h) (neg2 b17) (neg2 b18) (neg2 b376)
  have b508 : ¬ v 508 := u6x2 (d10511 v h) b476 b475 b208 b207 b206
  have b5 : ¬ v 5 := u4x0 (d13879 v h) (neg2 b6) (neg2 b17) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b1 : ¬ v 1 := u4x0 h.g0.c3 (neg2 b7) (neg2 b3) (neg2 b8)
  have b63 : ¬ v 63 := u9x0 (d13890 v h) b21 b443 b575 b20 b19 b475 b476 (neg2 b93)
  have b444 : ¬ v 444 := u12x0 (d14072 v h) b63 b1 (neg2 b7) (neg2 b102) b35 b508 (neg2 b36) (neg2 b8) b33 b5 (neg2 b69)
  have b576 : v 576 := u8x4 (d6887 v h) (neg2 b378) (neg2 b93) b475 b444 b476 b19 b20
  have b34 : v 34 := u9x3 (d13744 v h) b63 b21 b33 b443 b444 (neg2 b18) (neg2 b17) (neg2 b376)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b79 : ¬ v 79 := u2x1 h.g35.c3057 (neg2 b576)
  have b57 : v 57 := u2x0 h.g7.c596 (neg2 b65)
  have b75 : v 75 := u2x0 h.g13.c1148 (neg2 b65)
  have b178 : v 178 := u6x5 (d9832 v h) b79 (neg2 b57) b179 b177 b5
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b39 : ¬ v 39 := u4x3 h.g1.c105 (neg2 b7) (neg2 b13) (neg2 b36)
  have b193 : ¬ v 193 := u2x0 h.g11.c970 b39
  have b192 : v 192 := u6x5 (d9844 v h) b79 (neg2 b75) b193 b194 b35
  have b86 : v 86 := u2x1 h.g11.c965 (neg2 b192)
  have b38 : v 38 := u2x1 h.g11.c967 (neg2 b192)
  have b548 : v 548 := u9x0 (d6282 v h) b444 b475 (neg2 b86) b547 b443 b20 b476 b19
  have b22 : ¬ v 22 := u4x1 h.g4.c347 (neg2 b18) (neg2 b34) (neg2 b38)
  have b64 : v 64 := u2x1 h.g32.c2759 (neg2 b548)
  exact u3x3 h.g35.c3063 (neg2 b576) (neg2 b64) b22

theorem d14074 (v : Nat → Prop) (h : Inputs v) : v 9 ∨ v 1 ∨ v 80 ∨ ¬ v 34 ∨ v 3 ∨ v 20 ∨ v 35 ∨ v 508 ∨ v 243 ∨ ¬ v 36 ∨ ¬ v 18 ∨ ¬ v 8 ∨ v 33 ∨ v 91 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : ¬ v 9 := fun z => rejected (Or.inl z)
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b444 : ¬ v 444 := u4x0 (d13658 v h) (neg2 b138) b411 b60
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b108 : ¬ v 108 := u2x0 h.g7.c650 b91
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b75 : v 75 := u5x0 (d14025 v h) b9 b1 b33 (neg2 b84)
  have b73 : v 73 := u5x0 (d14026 v h) b9 b1 b33 (neg2 b84)
  have b98 : ¬ v 98 := u5x0 (d10004 v h) b9 b243 b242 b241
  have b58 : ¬ v 58 := u6x0 (d14030 v h) b9 b1 b508 b33 (neg2 b84)
  have b109 : ¬ v 109 := u2x0 h.g7.c653 b98
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b12 : ¬ v 12 := u4x1 h.g3.c244 (neg2 b8) (neg2 b36) (neg2 b38)
  have b22 : ¬ v 22 := u4x1 h.g4.c347 (neg2 b18) (neg2 b34) (neg2 b38)
  have b107 : ¬ v 107 := u2x0 h.g7.c649 b12
  have b222 : ¬ v 222 := u2x0 h.g12.c1091 b22
  have b72 : ¬ v 72 := u6x1 (d9784 v h) b58 b109 b108 b3 b107
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b40 : v 40 := u5x1 (d9484 v h) b72 b35 (neg2 b102) b444
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  exact u4x4 h.g4.c349 (neg2 b18) (neg2 b24) (neg2 b34) (neg2 b40)

theorem d14075 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ v 336 ∨ v 288 ∨ v 444 ∨ v 291 ∨ v 339 ∨ v 443 ∨ v 340 ∨ v 292 ∨ v 5 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b336 : ¬ v 336 := fun z => rejected (Or.inr (Or.inl z))
  have b288 : ¬ v 288 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b289 : ¬ v 289 := u2x0 h.g16.c1395 (neg2 b61)
  have b337 : ¬ v 337 := u2x0 h.g20.c1767 (neg2 b61)
  have b287 : ¬ v 287 := u7x6 (d10023 v h) b5 (neg2 b84) b292 b291 b289 b288
  have b335 : ¬ v 335 := u7x4 (d10079 v h) b5 (neg2 b84) b340 b337 b339 b336
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  exact u4x4 (d10342 v h) b335 b445 b443 b444

theorem d14076 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ v 10 ∨ ¬ v 377 ∨ ¬ v 19 ∨ ¬ v 34 ∨ v 444 ∨ v 443 ∨ v 253 ∨ ¬ v 102 ∨ v 35 ∨ v 508 ∨ ¬ v 18 ∨ v 252 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b16 : ¬ v 16 := u4x1 h.g2.c186 (neg2 b6) (neg2 b19) (neg2 b24)
  have b40 : ¬ v 40 := u4x3 h.g4.c349 (neg2 b18) (neg2 b24) (neg2 b34)
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b72 : v 72 := u5x0 (d9484 v h) b40 b35 (neg2 b102) b444
  have b612 : v 612 := u8x3 (d4989 v h) (neg2 b102) b35 b40 b508 b443 (neg2 b377) b444
  have b81 : v 81 := u6x0 (d9884 v h) (neg2 b72) b254 b10 b252 b253
  exact u2x2 h.g39.c3436 (neg2 b612) (neg2 b81)

theorem d14077 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ v 80 ∨ v 27 ∨ ¬ v 377 ∨ ¬ v 19 ∨ v 336 ∨ v 288 ∨ ¬ v 34 ∨ v 444 ∨ v 291 ∨ v 339 ∨ v 21 ∨ ¬ v 7 ∨ v 443 ∨ v 575 ∨ v 20 ∨ v 253 ∨ ¬ v 29 ∨ ¬ v 102 ∨ v 35 ∨ v 508 ∨ ¬ v 101 ∨ v 475 ∨ ¬ v 18 ∨ ¬ v 8 ∨ v 476 ∨ v 88 ∨ ¬ v 6 ∨ ¬ v 93 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b336 : ¬ v 336 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b288 : ¬ v 288 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))))))))
  have b607 : ¬ v 607 := u3x0 h.g38.c3389 (neg2 b377) b27
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b10 : ¬ v 10 := u4x3 h.g0.c19 (neg2 b7) (neg2 b9) (neg2 b8)
  have b28 : ¬ v 28 := u4x2 h.g0.c75 (neg2 b7) (neg2 b9) (neg2 b29)
  have b24 : ¬ v 24 := u14x0 (d14076 v h) b10 (neg2 b377) (neg2 b19) (neg2 b34) b444 b443 b253 (neg2 b102) b35 b508 (neg2 b18) b252 (neg2 b6)
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b73 : ¬ v 73 := u17x0 (d14063 v h) b259 b224 b80 b27 b336 b288 b444 b291 b339 b21 b443 b20 b35 (neg2 b101) b257 (neg2 b93)
  exact u10x10 (d14062 v h) b73 b607 b28 b24 b575 b20 (neg2 b101) b475 b476 (neg2 b93)

theorem d14078 (v : Nat → Prop) (h : Inputs v) : v 24 ∨ ¬ v 73 ∨ v 80 ∨ v 27 ∨ v 336 ∨ v 288 ∨ v 444 ∨ v 291 ∨ v 339 ∨ v 21 ∨ v 443 ∨ v 20 ∨ v 35 ∨ ¬ v 101 ∨ v 257 ∨ ¬ v 93 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : ¬ v 24 := fun z => rejected (Or.inl z)
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b336 : ¬ v 336 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b288 : ¬ v 288 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b257 : ¬ v 257 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  exact u17x17 (d14063 v h) (neg2 b73) b259 b224 b80 b27 b336 b288 b444 b291 b339 b21 b443 b20 b35 (neg2 b101) b257 (neg2 b93)

theorem d14079 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 1 ∨ v 9 ∨ ¬ v 377 ∨ ¬ v 34 ∨ ¬ v 57 ∨ v 444 ∨ v 443 ∨ v 248 ∨ ¬ v 102 ∨ v 35 ∨ v 508 ∨ ¬ v 18 ∨ ¬ v 17 ∨ v 247 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b248 : ¬ v 248 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b40 : ¬ v 40 := u4x3 h.g4.c349 (neg2 b18) (neg2 b24) (neg2 b34)
  have b15 : ¬ v 15 := u4x1 h.g0.c35 (neg2 b1) (neg2 b17) (neg2 b24)
  have b612 : v 612 := u8x3 (d4989 v h) (neg2 b102) b35 b40 b508 b443 (neg2 b377) b444
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b81 : ¬ v 81 := u2x1 h.g39.c3436 (neg2 b612)
  exact u6x6 (d9880 v h) b81 (neg2 b57) b248 b249 b9 b247

theorem d14080 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 19 ∨ ¬ v 57 ∨ v 3 ∨ v 21 ∨ ¬ v 7 ∨ v 443 ∨ v 575 ∨ v 20 ∨ v 208 ∨ ¬ v 18 ∨ v 476 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b5 : ¬ v 5 := u4x0 (d13879 v h) (neg2 b6) (neg2 b17) (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b8 : v 8 := u6x0 (d14037 v h) b476 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b339 : ¬ v 339 := u4x0 (d11567 v h) (neg2 b138) (neg2 b173) (neg2 b18)
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b444 : ¬ v 444 := u4x0 (d13658 v h) (neg2 b138) b411 b60
  have b288 : ¬ v 288 := u3x0 h.g16.c1388 (neg2 b57) b5
  have b336 : ¬ v 336 := u3x0 h.g20.c1760 (neg2 b57) b5
  have b61 : ¬ v 61 := u11x0 (d14075 v h) b336 b288 b444 b291 b339 b443 b340 b292 b5 (neg2 b84)
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b475 : ¬ v 475 := u4x0 (d13466 v h) (neg2 b17) (neg2 b18) (neg2 b376)
  have b508 : ¬ v 508 := u6x2 (d10511 v h) b476 b475 b208 b207 b206
  have b34 : v 34 := u13x0 (d13949 v h) b575 b20 b21 b508 (neg2 b138) b411 (neg2 b18) b476 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b304 : ¬ v 304 := u7x0 (d12715 v h) b207 (neg2 b36) b208 (neg2 b102) b242 (neg2 b69)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b80 : ¬ v 80 := u10x1 (d13930 v h) b27 (neg2 b57) (neg2 b101) b443 b444 b291 b339 b5 (neg2 b84)
  have b9 : ¬ v 9 := u29x0 (d14077 v h) b80 b27 (neg2 b377) (neg2 b19) b336 b288 (neg2 b34) b444 b291 b339 b21 (neg2 b7) b443 b575 b20 b253 (neg2 b29) (neg2 b102) b35 b508 (neg2 b101) b475 (neg2 b18) (neg2 b8) b476 b88 (neg2 b6) (neg2 b93)
  have b300 : ¬ v 300 := u3x0 h.g17.c1478 (neg2 b57) b9
  have b1 : v 1 := u15x1 (d14074 v h) b9 b80 (neg2 b34) b3 b20 b35 b508 b243 (neg2 b36) (neg2 b18) (neg2 b8) b33 b91 (neg2 b69)
  have b24 : ¬ v 24 := u15x0 (d14079 v h) (neg2 b1) b9 (neg2 b377) (neg2 b34) (neg2 b57) b444 b443 b248 (neg2 b102) b35 b508 (neg2 b18) (neg2 b17) b247
  have b73 : ¬ v 73 := u16x1 (d14078 v h) b24 b80 b27 b336 b288 b444 b291 b339 b21 b443 b20 b35 (neg2 b101) b257 (neg2 b93)
  have b79 : v 79 := u2x1 h.g10.c865 b73
  have b576 : ¬ v 576 := u2x0 h.g35.c3057 (neg2 b79)
  have b301 : ¬ v 301 := u3x0 h.g17.c1488 (neg2 b79) b21
  have b347 : ¬ v 347 := u9x0 (d13675 v h) b575 (neg2 b19) b21 b576 (neg2 b138) b411 (neg2 b6) (neg2 b69)
  have b299 : ¬ v 299 := u7x2 (d10036 v h) b9 (neg2 b84) b301 b300 b303 b304
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  exact u2x2 h.g29.c2560 (neg2 b509) b299

theorem d14081 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 20 ∨ ¬ v 378 ∨ ¬ v 18 ∨ v 476 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b7 : v 7 := u9x0 (d14071 v h) b20 (neg2 b378) (neg2 b18) b476 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b547 : ¬ v 547 := u3x0 h.g31.c2755 (neg2 b378) b20
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b8 : v 8 := u6x0 (d14037 v h) b476 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : ¬ v 208 := u8x0 (d14052 v h) (neg2 b378) (neg2 b18) b476 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b475 : ¬ v 475 := u4x0 (d13466 v h) (neg2 b17) (neg2 b18) (neg2 b376)
  have b508 : ¬ v 508 := u6x2 (d10511 v h) b476 b475 b208 b207 b206
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b5 : ¬ v 5 := u4x0 (d13879 v h) (neg2 b6) (neg2 b17) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b3 : ¬ v 3 := u10x0 (d14073 v h) b21 b20 (neg2 b378) (neg2 b18) b476 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b339 : ¬ v 339 := u4x0 (d11567 v h) (neg2 b138) (neg2 b173) (neg2 b18)
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  have b444 : ¬ v 444 := u4x0 (d13658 v h) (neg2 b138) b411 b60
  have b57 : v 57 := u13x0 (d13942 v h) b20 b21 (neg2 b378) b208 (neg2 b138) b411 (neg2 b18) b476 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b34 : v 34 := u13x0 (d13949 v h) b575 b20 b21 b508 (neg2 b138) b411 (neg2 b18) b476 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b288 : ¬ v 288 := u3x0 h.g16.c1388 (neg2 b57) b5
  have b336 : ¬ v 336 := u3x0 h.g20.c1760 (neg2 b57) b5
  have b19 : v 19 := u18x0 (d13956 v h) (neg2 b57) b547 b575 b20 b21 (neg2 b7) (neg2 b29) b508 (neg2 b101) (neg2 b36) b3 (neg2 b18) b476 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b61 : ¬ v 61 := u11x0 (d14075 v h) b336 b288 b444 b291 b339 b443 b340 b292 b5 (neg2 b84)
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b27 : v 27 := u16x0 (d14080 v h) (neg2 b19) (neg2 b57) b3 b21 (neg2 b7) b443 b575 b20 b208 (neg2 b18) b476 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b28 : ¬ v 28 := u4x3 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b27)
  have b10 : ¬ v 10 := u4x1 h.g2.c211 (neg2 b6) (neg2 b27) (neg2 b29)
  have b607 : ¬ v 607 := u3x0 h.g38.c3390 (neg2 b378) b28
  have b24 : ¬ v 24 := u14x0 (d14076 v h) b10 (neg2 b377) (neg2 b19) (neg2 b34) b444 b443 b253 (neg2 b102) b35 b508 (neg2 b18) b252 (neg2 b6)
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b73 : v 73 := u10x0 (d14062 v h) b607 b28 b24 b575 b20 (neg2 b101) b475 b476 (neg2 b93)
  have b81 : v 81 := u6x0 (d9888 v h) (neg2 b73) b259 b21 b257 b258
  have b337 : ¬ v 337 := u3x0 h.g20.c1772 (neg2 b81) b35
  have b289 : ¬ v 289 := u3x0 h.g16.c1400 (neg2 b81) b35
  have b335 : ¬ v 335 := u7x4 (d10079 v h) b5 (neg2 b84) b340 b337 b339 b336
  have b287 : ¬ v 287 := u7x6 (d10023 v h) b5 (neg2 b84) b292 b291 b289 b288
  have b445 : v 445 := u4x1 (d10342 v h) b335 b443 b444
  exact u2x2 h.g26.c2308 (neg2 b445) b287

theorem d14082 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 378 ∨ ¬ v 18 ∨ v 476 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b8 : v 8 := u6x0 (d14037 v h) b476 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : ¬ v 208 := u8x0 (d14052 v h) (neg2 b378) (neg2 b18) b476 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b475 : ¬ v 475 := u4x0 (d13466 v h) (neg2 b17) (neg2 b18) (neg2 b376)
  have b508 : ¬ v 508 := u6x2 (d10511 v h) b476 b475 b208 b207 b206
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b5 : ¬ v 5 := u4x0 (d13879 v h) (neg2 b6) (neg2 b17) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b21 : v 21 := u9x0 (d14081 v h) b20 (neg2 b378) (neg2 b18) b476 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b19 : v 19 := u9x0 (d14070 v h) (neg2 b21) b443 b575 b20 (neg2 b18) b476 (neg2 b17) (neg2 b69)
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b3 : ¬ v 3 := u4x0 h.g2.c170 (neg2 b6) (neg2 b17) (neg2 b19)
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b10 : ¬ v 10 := u4x1 h.g2.c183 (neg2 b6) (neg2 b19) (neg2 b21)
  have b27 : ¬ v 27 := u4x2 h.g3.c323 (neg2 b19) (neg2 b21) (neg2 b29)
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b571 : ¬ v 571 := u2x0 (d8450 v h) b3
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b339 : ¬ v 339 := u4x0 (d11567 v h) (neg2 b138) (neg2 b173) (neg2 b18)
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  have b444 : ¬ v 444 := u4x0 (d13658 v h) (neg2 b138) b411 b60
  have b62 : v 62 := u9x2 (d13502 v h) (neg2 b29) b444 b443 (neg2 b21) b20 (neg2 b17) (neg2 b18) (neg2 b376)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  have b80 : ¬ v 80 := u10x1 (d13930 v h) b27 (neg2 b57) (neg2 b101) b443 b444 b291 b339 b5 (neg2 b84)
  have b61 : ¬ v 61 := u11x0 (d14075 v h) b336 b288 b444 b291 b339 b443 b340 b292 b5 (neg2 b84)
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b16 : ¬ v 16 := u4x1 h.g2.c186 (neg2 b6) (neg2 b19) (neg2 b24)
  have b34 : ¬ v 34 := u14x4 (d14076 v h) (neg2 b24) b10 (neg2 b377) (neg2 b19) b444 b443 b253 (neg2 b102) b35 b508 (neg2 b18) b252 (neg2 b6)
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b347 : ¬ v 347 := u11x0 (d13772 v h) b33 b34 b10 b4 (neg2 b92) b571 b411 (neg2 b18) (neg2 b17) b60
  have b81 : v 81 := u6x0 (d9884 v h) (neg2 b72) b254 b10 b252 b253
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b612 : ¬ v 612 := u2x0 h.g39.c3436 (neg2 b81)
  exact u12x12 (d12731 v h) b476 b612 (neg2 b62) b475 b443 b575 (neg2 b509) b207 b20 (neg2 b93) (neg2 b102) b206

theorem d14083 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 444 ∨ v 443 ∨ v 19 ∨ ¬ v 20 ∨ v 340 ∨ v 292 ∨ v 508 ∨ ¬ v 36 ∨ ¬ v 18 ∨ v 507 ∨ v 5 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b63 : v 63 := u9x2 (d13809 v h) (neg2 b36) b444 b443 b21 (neg2 b18) (neg2 b20) (neg2 b17) (neg2 b376)
  have b288 : ¬ v 288 := u2x0 h.g16.c1384 (neg2 b63)
  have b336 : ¬ v 336 := u2x0 h.g20.c1756 (neg2 b63)
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b61 : ¬ v 61 := u11x0 (d14075 v h) b336 b288 b444 b291 b339 b443 b340 b292 b5 (neg2 b84)
  have b575 : v 575 := u9x0 (d13753 v h) b21 b508 b576 b19 b443 b444 b507 (neg2 b93)
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  exact u3x3 h.g34.c3051 (neg2 b575) (neg2 b377) b19

theorem d14084 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ ¬ v 18 ∨ v 476 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b475 : ¬ v 475 := u4x0 (d13466 v h) (neg2 b17) (neg2 b18) (neg2 b376)
  have b8 : v 8 := u6x0 (d14037 v h) b476 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b5 : ¬ v 5 := u4x0 (d13879 v h) (neg2 b6) (neg2 b17) (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b208 : ¬ v 208 := u8x0 (d14052 v h) (neg2 b378) (neg2 b18) b476 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b508 : ¬ v 508 := u6x2 (d10511 v h) b476 b475 b208 b207 b206
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b20 : v 20 := u8x0 (d14082 v h) (neg2 b378) (neg2 b18) b476 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b3 : ¬ v 3 := u4x0 h.g2.c171 (neg2 b8) (neg2 b17) (neg2 b20)
  have b4 : ¬ v 4 := u4x0 h.g2.c177 (neg2 b8) (neg2 b18) (neg2 b20)
  have b19 : ¬ v 19 := u4x2 h.g2.c182 (neg2 b6) (neg2 b8) (neg2 b20)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b571 : ¬ v 571 := u2x0 (d8450 v h) b3
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b443 : ¬ v 443 := u3x1 (d10454 v h) b411 (neg2 b138)
  have b444 : ¬ v 444 := u4x0 (d13658 v h) (neg2 b138) b411 b60
  have b21 : v 21 := u14x0 (d14083 v h) b444 b443 b19 (neg2 b20) b340 b292 b508 (neg2 b36) (neg2 b18) b507 b5 (neg2 b17) (neg2 b69)
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b347 : ¬ v 347 := u11x0 (d13772 v h) b33 b34 b10 b4 (neg2 b92) b571 b411 (neg2 b18) (neg2 b17) b60
  have b612 : v 612 := u9x1 (d13822 v h) b508 b347 b37 b34 (neg2 b102) b411 b507 b60
  have b63 : v 63 := u7x2 (d13506 v h) b347 b33 b34 (neg2 b17) (neg2 b18) (neg2 b376)
  exact u3x3 h.g39.c3441 (neg2 b612) (neg2 b63) b37

theorem d14085 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 343 ∨ v 342 ∨ v 295 ∨ v 294 ∨ ¬ v 75 ∨ ¬ v 57 ∨ v 79 ∨ v 475 ∨ ¬ v 8 ∨ v 476 ∨ v 5 ∨ ¬ v 6 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b343 : ¬ v 343 := fun z => rejected (Or.inr (Or.inl z))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b295 : ¬ v 295 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b294 : ¬ v 294 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b194 : ¬ v 194 := u2x0 h.g11.c971 b100
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b7 : v 7 := u12x0 (d13790 v h) b345 b297 b476 b346 b298 b343 b342 b295 b294 b475 (neg2 b84)
  have b178 : v 178 := u6x5 (d9832 v h) b79 (neg2 b57) b179 b177 b5
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b39 : ¬ v 39 := u4x3 h.g1.c105 (neg2 b7) (neg2 b13) (neg2 b36)
  have b193 : ¬ v 193 := u2x0 h.g11.c970 b39
  have b192 : v 192 := u6x5 (d9844 v h) b79 (neg2 b75) b193 b194 b35
  have b86 : v 86 := u2x1 h.g11.c965 (neg2 b192)
  have b293 : ¬ v 293 := u7x4 (d10031 v h) b20 (neg2 b86) b298 b295 b297 b294
  have b341 : ¬ v 341 := u7x4 (d10087 v h) b20 (neg2 b86) b342 b343 b345 b346
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  exact u4x4 (d10359 v h) b341 b477 b476 b475

theorem d14086 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 102 ∨ v 444 ∨ v 443 ∨ v 339 ∨ v 291 ∨ v 337 ∨ v 289 ∨ v 336 ∨ v 288 ∨ v 5 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b336 : ¬ v 336 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b288 : ¬ v 288 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b287 : ¬ v 287 := u7x6 (d10023 v h) b5 (neg2 b84) b292 b291 b289 b288
  have b335 : ¬ v 335 := u7x4 (d10079 v h) b5 (neg2 b84) b340 b337 b339 b336
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  exact u4x4 (d10342 v h) b335 b445 b443 b444

theorem d14087 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ v 476 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b8 : v 8 := u6x0 (d14037 v h) b476 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b5 : ¬ v 5 := u4x0 (d13879 v h) (neg2 b6) (neg2 b17) (neg2 b69)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b108 : ¬ v 108 := u2x0 h.g7.c650 b91
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b172 : ¬ v 172 := u3x0 h.g10.c899 (neg2 b84) b5
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b475 : ¬ v 475 := u4x0 (d13466 v h) (neg2 b17) (neg2 b18) (neg2 b376)
  have b378 : ¬ v 378 := u7x0 (d14084 v h) (neg2 b18) b476 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b79 : ¬ v 79 := u2x1 h.g27.c2404 b378
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b294 : ¬ v 294 := u2x0 h.g16.c1428 (neg2 b62)
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  have b342 : ¬ v 342 := u2x0 h.g20.c1800 (neg2 b62)
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b20 : v 20 := u14x0 (d14085 v h) b343 b342 b295 b294 (neg2 b75) (neg2 b57) b79 b475 (neg2 b8) b476 b5 (neg2 b6) (neg2 b69)
  have b3 : ¬ v 3 := u4x0 h.g2.c171 (neg2 b8) (neg2 b17) (neg2 b20)
  have b19 : ¬ v 19 := u4x2 h.g2.c182 (neg2 b6) (neg2 b8) (neg2 b20)
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b443 : ¬ v 443 := u3x1 (d10454 v h) b411 (neg2 b138)
  have b444 : ¬ v 444 := u4x0 (d13658 v h) (neg2 b138) b411 b60
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b35 : v 35 := u12x0 (d14086 v h) (neg2 b102) b444 b443 b339 b291 b337 b289 b336 b288 b5 (neg2 b84)
  have b36 : ¬ v 36 := u4x3 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b35)
  have b12 : ¬ v 12 := u4x1 h.g2.c240 (neg2 b6) (neg2 b35) (neg2 b38)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b27 : v 27 := u4x2 (d8494 v h) (neg2 b62) b36 b172
  have b107 : ¬ v 107 := u2x0 h.g7.c649 b12
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b30 : ¬ v 30 := u4x1 h.g5.c436 (neg2 b27) (neg2 b35) (neg2 b38)
  have b109 : v 109 := u6x2 (d9784 v h) b58 (neg2 b72) b108 b3 b107
  have b25 : ¬ v 25 := u4x2 (d9475 v h) (neg2 b17) (neg2 b138) (neg2 b94)
  have b117 : ¬ v 117 := u2x0 h.g7.c677 b30
  have b16 : v 16 := u2x1 h.g7.c655 (neg2 b109)
  have b119 : v 119 := u6x2 (d9793 v h) b58 (neg2 b74) b117 b25 b118
  have b32 : ¬ v 32 := u4x3 h.g2.c214 (neg2 b6) (neg2 b16) (neg2 b27)
  exact u2x2 h.g8.c683 (neg2 b119) b32

theorem d14088 (v : Nat → Prop) (h : Inputs v) : v 9 ∨ v 373 ∨ ¬ v 102 ∨ v 33 ∨ v 612 ∨ ¬ v 379 ∨ v 508 ∨ v 475 ∨ v 476 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : ¬ v 9 := fun z => rejected (Or.inl z)
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b375 : v 375 := u11x0 (d13843 v h) b9 b612 b373 b508 (neg2 b379) b25 b475 b476 (neg2 b102) b33
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b509 : v 509 := u4x2 (d10463 v h) (neg2 b323) b33 b508
  have b477 : v 477 := u4x2 (d10446 v h) b25 (neg2 b323) b476
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  exact u5x5 (d12729 v h) b614 b612 (neg2 b477) (neg2 b509) (neg2 b102)

theorem d14089 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ ¬ v 379 ∨ v 35 ∨ v 20 ∨ v 19 ∨ v 18 ∨ v 476 ∨ v 33 ∨ v 5 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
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
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b62 : ¬ v 62 := u8x6 (d9531 v h) b20 (neg2 b93) b575 b476 b475 b19 b443
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b508 : ¬ v 508 := u6x2 (d10511 v h) b476 b475 b208 b207 b206
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b172 : ¬ v 172 := u3x0 h.g10.c899 (neg2 b84) b5
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b193 : v 193 := u5x1 (d8224 v h) b35 b172 b192 (neg2 b444)
  have b57 : v 57 := u2x0 h.g7.c592 (neg2 b61)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b373 : ¬ v 373 := u3x0 h.g23.c2050 (neg2 b61) b5
  have b540 : ¬ v 540 := u3x0 h.g31.c2681 (neg2 b61) b5
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b178 : v 178 := u6x5 (d9832 v h) b79 (neg2 b57) b179 b177 b5
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b7 : ¬ v 7 := u4x0 h.g1.c105 (neg2 b13) (neg2 b36) (neg2 b39)
  have b26 : v 26 := u8x1 (d13727 v h) b576 b476 (neg2 b378) b7 b18 b20 (neg2 b69)
  have b1 : v 1 := u8x0 (d12363 v h) b475 b7 b540 b373 b476 (neg2 b378) (neg2 b84)
  have b25 : ¬ v 25 := u4x2 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b26)
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  exact u10x10 (d14088 v h) b9 b373 (neg2 b102) b33 b612 (neg2 b379) b508 b475 b476 b25

theorem d14090 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 476 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b8 : v 8 := u6x0 (d14037 v h) b476 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b18 : ¬ v 18 := u6x0 (d14087 v h) b476 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b20 : ¬ v 20 := u4x3 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b17)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b62 : ¬ v 62 := u8x6 (d9531 v h) b20 (neg2 b93) b575 b476 b475 b19 b443
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b194 : ¬ v 194 := u2x0 h.g11.c971 b100
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b5 : ¬ v 5 := u4x0 (d13879 v h) (neg2 b6) (neg2 b17) (neg2 b69)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b63 : ¬ v 63 := u9x0 (d13890 v h) b21 b443 b575 b20 b19 b475 b476 (neg2 b93)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b444 : ¬ v 444 := u10x0 (d14089 v h) (neg2 b379) b35 b20 b19 b18 b476 b33 b5 (neg2 b69)
  have b576 : v 576 := u8x4 (d6887 v h) (neg2 b378) (neg2 b93) b475 b444 b476 b19 b20
  have b27 : v 27 := u13x1 (d14056 v h) b444 b19 (neg2 b3) b21 b443 b575 b20 b475 b476 b33 (neg2 b6) (neg2 b93)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b79 : ¬ v 79 := u2x1 h.g35.c3057 (neg2 b576)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b28 : ¬ v 28 := u4x3 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b27)
  have b10 : ¬ v 10 := u4x1 h.g2.c211 (neg2 b6) (neg2 b27) (neg2 b29)
  have b57 : v 57 := u2x0 h.g7.c596 (neg2 b65)
  have b72 : v 72 := u2x0 h.g8.c734 (neg2 b65)
  have b73 : v 73 := u2x0 h.g10.c872 (neg2 b65)
  have b75 : v 75 := u2x0 h.g13.c1148 (neg2 b65)
  have b288 : ¬ v 288 := u2x0 h.g16.c1386 (neg2 b65)
  have b294 : ¬ v 294 := u2x0 h.g16.c1431 (neg2 b65)
  have b336 : ¬ v 336 := u2x0 h.g20.c1758 (neg2 b65)
  have b342 : ¬ v 342 := u2x0 h.g20.c1803 (neg2 b65)
  have b193 : v 193 := u6x2 (d9844 v h) b79 (neg2 b75) b194 b35 b192
  have b178 : v 178 := u6x5 (d9832 v h) b79 (neg2 b57) b179 b177 b5
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b7 : ¬ v 7 := u4x0 h.g1.c105 (neg2 b13) (neg2 b36) (neg2 b39)
  have b80 : ¬ v 80 := u12x3 (d13836 v h) b28 b297 b345 b342 b294 b476 b475 b346 b298 b7 (neg2 b84)
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b81 : v 81 := u6x0 (d9884 v h) (neg2 b72) b254 b10 b252 b253
  have b337 : ¬ v 337 := u3x0 h.g20.c1772 (neg2 b81) b35
  have b289 : ¬ v 289 := u3x0 h.g16.c1400 (neg2 b81) b35
  exact u12x12 (d14086 v h) b35 (neg2 b102) b444 b443 b339 b291 b337 b289 b336 b288 b5 (neg2 b84)

theorem d14091 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ v 20 ∨ v 19 ∨ v 18 ∨ ¬ v 8 ∨ v 476 ∨ v 33 ∨ v 5 ∨ ¬ v 6 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b379 : ¬ v 379 := u10x1 (d14089 v h) (neg2 b444) b35 b20 b19 b18 b476 b33 b5 (neg2 b69)
  have b57 : v 57 := u2x0 h.g7.c592 (neg2 b61)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b294 : ¬ v 294 := u2x0 h.g16.c1427 (neg2 b61)
  have b342 : ¬ v 342 := u2x0 h.g20.c1799 (neg2 b61)
  have b82 : ¬ v 82 := u2x1 h.g29.c2533 b379
  have b83 : ¬ v 83 := u2x1 h.g29.c2534 b379
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b343 : ¬ v 343 := u2x0 h.g20.c1811 b83
  exact u14x14 (d14085 v h) b20 b343 b342 b295 b294 (neg2 b75) (neg2 b57) b79 b475 (neg2 b8) b476 b5 (neg2 b6) (neg2 b69)

theorem d14092 (v : Nat → Prop) (h : Inputs v) : ¬ v 411 ∨ v 7 ∨ ¬ v 378 ∨ ¬ v 137 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b411 : v 411 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b373 : ¬ v 373 := u4x2 h.g40.c3559 (neg2 b69) (neg2 b137) (neg2 b411)
  have b375 : ¬ v 375 := u4x2 h.g40.c3561 (neg2 b69) (neg2 b137) (neg2 b411)
  have b374 : ¬ v 374 := u4x2 h.g40.c3560 (neg2 b69) (neg2 b137) (neg2 b411)
  exact u5x5 (d10305 v h) b7 (neg2 b378) b374 b375 b373

theorem d14093 (v : Nat → Prop) (h : Inputs v) : v 476 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b476 : ¬ v 476 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b5 : ¬ v 5 := u4x0 (d13879 v h) (neg2 b6) (neg2 b17) (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b8 : v 8 := u6x0 (d14037 v h) b476 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b18 : ¬ v 18 := u6x0 (d14087 v h) b476 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b20 : ¬ v 20 := u4x3 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b17)
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b62 : ¬ v 62 := u8x6 (d9531 v h) b20 (neg2 b93) b575 b476 b475 b19 b443
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b194 : ¬ v 194 := u2x0 h.g11.c971 b100
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b21 : v 21 := u6x0 (d14090 v h) b476 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b444 : ¬ v 444 := u10x0 (d14091 v h) b20 b19 b18 (neg2 b8) b476 b33 b5 (neg2 b6) (neg2 b69)
  have b576 : v 576 := u8x4 (d6887 v h) (neg2 b378) (neg2 b93) b475 b444 b476 b19 b20
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b79 : ¬ v 79 := u2x1 h.g35.c3057 (neg2 b576)
  have b57 : v 57 := u2x0 h.g7.c596 (neg2 b65)
  have b72 : v 72 := u2x0 h.g8.c734 (neg2 b65)
  have b73 : v 73 := u2x0 h.g10.c872 (neg2 b65)
  have b74 : v 74 := u2x0 h.g11.c1010 (neg2 b65)
  have b75 : v 75 := u2x0 h.g13.c1148 (neg2 b65)
  have b288 : ¬ v 288 := u2x0 h.g16.c1386 (neg2 b65)
  have b294 : ¬ v 294 := u2x0 h.g16.c1431 (neg2 b65)
  have b336 : ¬ v 336 := u2x0 h.g20.c1758 (neg2 b65)
  have b342 : ¬ v 342 := u2x0 h.g20.c1803 (neg2 b65)
  have b193 : v 193 := u6x2 (d9844 v h) b79 (neg2 b75) b194 b35 b192
  have b178 : v 178 := u6x5 (d9832 v h) b79 (neg2 b57) b179 b177 b5
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b7 : ¬ v 7 := u4x0 h.g1.c105 (neg2 b13) (neg2 b36) (neg2 b39)
  have b411 : ¬ v 411 := u5x0 (d14092 v h) b7 (neg2 b378) (neg2 b137) (neg2 b69)
  have b27 : v 27 := u13x0 (d14003 v h) (neg2 b13) (neg2 b74) b79 b444 b189 b411 b475 b187 (neg2 b2) b18 b476 b60
  have b28 : ¬ v 28 := u4x3 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b27)
  have b80 : ¬ v 80 := u12x3 (d13836 v h) b28 b297 b345 b342 b294 b476 b475 b346 b298 b7 (neg2 b84)
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b81 : v 81 := u6x0 (d9884 v h) (neg2 b72) b254 b10 b252 b253
  have b337 : ¬ v 337 := u3x0 h.g20.c1772 (neg2 b81) b35
  have b289 : ¬ v 289 := u3x0 h.g16.c1400 (neg2 b81) b35
  exact u12x12 (d14086 v h) b35 (neg2 b102) b444 b443 b339 b291 b337 b289 b336 b288 b5 (neg2 b84)

theorem d14094 (v : Nat → Prop) (h : Inputs v) : v 253 ∨ v 81 ∨ v 21 ∨ ¬ v 3 ∨ v 8 ∨ ¬ v 29 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b253 : ¬ v 253 := fun z => rejected (Or.inl z)
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b476 : v 476 := u5x0 (d14093 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b259 : v 259 := u6x2 (d9888 v h) b81 (neg2 b73) b21 b257 b258
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b218 : v 218 := u13x1 (d13705 v h) b88 (neg2 b3) b253 b8 b21 b80 (neg2 b73) (neg2 b72) b81 (neg2 b29) (neg2 b17) (neg2 b69)
  have b10 : v 10 := u6x3 (d9884 v h) b81 (neg2 b72) b254 b252 b253
  have b94 : v 94 := u2x1 h.g12.c1078 (neg2 b218)
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  exact u3x3 h.g10.c908 (neg2 b173) (neg2 b94) b27

theorem d14095 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ v 540 ∨ v 15 ∨ v 1 ∨ ¬ v 137 ∨ ¬ v 95 ∨ v 16 ∨ v 59 ∨ v 612 ∨ ¬ v 508 ∨ v 543 ∨ v 544 ∨ ¬ v 18 ∨ ¬ v 102 ∨ v 318 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inl z))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b318 : ¬ v 318 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b66 : ¬ v 66 := u3x1 h.g29.c2559 (neg2 b508) b40
  have b321 : ¬ v 321 := u3x0 h.g18.c1641 (neg2 b95) b40
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b317 : ¬ v 317 := u11x0 (d12671 v h) b321 b543 b373 b16 b544 (neg2 b17) (neg2 b137) (neg2 b18) b318 (neg2 b69)
  have b365 : ¬ v 365 := u7x0 (d12670 v h) b540 (neg2 b382) b15 b59 b1 (neg2 b84)
  have b614 : v 614 := u4x1 (d10271 v h) b317 b612 (neg2 b102)
  exact u2x2 h.g39.c3452 (neg2 b614) b365

theorem d14096 (v : Nat → Prop) (h : Inputs v) : v 540 ∨ ¬ v 94 ∨ v 15 ∨ v 1 ∨ ¬ v 137 ∨ ¬ v 95 ∨ v 16 ∨ v 59 ∨ ¬ v 508 ∨ v 543 ∨ v 544 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 476 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b540 : ¬ v 540 := fun z => rejected (Or.inl z)
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b612 : ¬ v 612 := u3x0 (d13544 v h) (neg2 b508) (neg2 b476)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b318 : ¬ v 318 := u2x0 h.g18.c1610 (neg2 b62)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b40 : v 40 := u17x0 (d14095 v h) b540 b15 b1 (neg2 b137) (neg2 b95) b16 b59 b612 (neg2 b508) b543 b544 (neg2 b18) (neg2 b102) b318 (neg2 b17) (neg2 b69)
  have b32 : ¬ v 32 := u4x1 h.g5.c438 (neg2 b27) (neg2 b35) (neg2 b40)
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b321 : ¬ v 321 := u3x0 h.g18.c1640 (neg2 b94) b32
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b317 : ¬ v 317 := u11x0 (d12671 v h) b321 b543 b373 b16 b544 (neg2 b17) (neg2 b137) (neg2 b18) b318 (neg2 b69)
  have b365 : ¬ v 365 := u7x0 (d12670 v h) b540 (neg2 b382) b15 b59 b1 (neg2 b84)
  have b614 : v 614 := u4x1 (d10271 v h) b317 b612 (neg2 b102)
  exact u2x2 h.g39.c3452 (neg2 b614) b365

theorem d14097 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ ¬ v 3 ∨ v 8 ∨ v 19 ∨ ¬ v 378 ∨ ¬ v 18 ∨ v 20 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b476 : v 476 := u5x0 (d14093 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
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
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b508 : v 508 := u9x2 (d13753 v h) b575 b21 b576 b19 b443 b444 b507 (neg2 b93)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b59 : ¬ v 59 := u3x1 h.g29.c2553 (neg2 b508) b33
  have b259 : v 259 := u6x2 (d9888 v h) b81 (neg2 b73) b21 b257 b258
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b253 : v 253 := u10x0 (d14094 v h) b81 b21 (neg2 b3) b8 (neg2 b29) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b95 : v 95 := u2x1 h.g14.c1216 (neg2 b253)
  have b92 : ¬ v 92 := u2x1 h.g14.c1217 (neg2 b253)
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b87 : ¬ v 87 := u5x0 (d6976 v h) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b18)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b94 : v 94 := u9x1 (d13633 v h) b87 b8 b80 (neg2 b73) (neg2 b72) (neg2 b3) b20 (neg2 b17)
  have b540 : v 540 := u16x0 (d14096 v h) (neg2 b94) b15 b1 (neg2 b137) (neg2 b95) b16 b59 (neg2 b508) b543 b544 (neg2 b18) (neg2 b102) (neg2 b476) (neg2 b17) (neg2 b69)
  have b64 : v 64 := u2x1 h.g31.c2677 (neg2 b540)
  have b30 : v 30 := u3x2 h.g28.c2431 (neg2 b476) (neg2 b64)
  have b38 : v 38 := u3x2 h.g29.c2557 (neg2 b508) (neg2 b64)
  exact u5x5 (d9406 v h) (neg2 b173) (neg2 b30) (neg2 b38) (neg2 b95) (neg2 b94)

theorem d14098 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 8 ∨ v 19 ∨ ¬ v 378 ∨ ¬ v 18 ∨ v 20 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b476 : v 476 := u5x0 (d14093 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b318 : ¬ v 318 := u2x0 h.g18.c1610 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b21 : v 21 := u11x0 (d14097 v h) (neg2 b3) b8 b19 (neg2 b378) (neg2 b18) b20 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b607 : ¬ v 607 := u3x0 h.g38.c3388 (neg2 b376) b26
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b94 : v 94 := u9x1 (d13633 v h) b87 b8 b80 (neg2 b73) (neg2 b72) (neg2 b3) b20 (neg2 b17)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b218 : v 218 := u11x5 (d13885 v h) b80 b222 b217 (neg2 b73) (neg2 b72) b20 (neg2 b3) b8 (neg2 b17) b223
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b138 : ¬ v 138 := u3x0 h.g9.c770 (neg2 b94) b26
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b31 : ¬ v 31 := u4x3 h.g2.c213 (neg2 b6) (neg2 b14) (neg2 b27)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b32 : ¬ v 32 := u4x3 h.g4.c333 (neg2 b21) (neg2 b24) (neg2 b29)
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b321 : ¬ v 321 := u3x0 h.g18.c1640 (neg2 b94) b32
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b608 : ¬ v 608 := u2x0 h.g38.c3394 b66
  have b317 : ¬ v 317 := u11x0 (d12671 v h) b321 b543 b373 b16 b544 (neg2 b17) (neg2 b137) (neg2 b18) b318 (neg2 b69)
  have b610 : v 610 := u5x1 (d10263 v h) b317 b608 (neg2 b101) b607
  have b365 : v 365 := u2x1 h.g38.c3411 (neg2 b610)
  have b410 : ¬ v 410 := u2x0 h.g24.c2146 (neg2 b365)
  have b582 : ¬ v 582 := u3x0 h.g35.c3121 (neg2 b365) b32
  have b409 : v 409 := u5x2 (d9726 v h) b59 (neg2 b382) b410 b15
  have b275 : ¬ v 275 := u5x1 (d10483 v h) b25 b582 (neg2 b94) b580
  exact u2x2 h.g24.c2142 (neg2 b409) b275

theorem d14099 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ v 540 ∨ v 35 ∨ ¬ v 24 ∨ v 612 ∨ ¬ v 508 ∨ v 3 ∨ v 411 ∨ ¬ v 18 ∨ ¬ v 102 ∨ v 444 ∨ v 33 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b59 : ¬ v 59 := u3x1 h.g29.c2553 (neg2 b508) b33
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b539 : ¬ v 539 := u4x0 (d11399 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b2 : ¬ v 2 := u4x0 h.g0.c41 (neg2 b15) (neg2 b18) (neg2 b24)
  have b1 : ¬ v 1 := u4x0 h.g0.c35 (neg2 b15) (neg2 b17) (neg2 b24)
  have b281 : ¬ v 281 := u13x2 (d13711 v h) b33 b540 b2 b3 b35 b444 b612 (neg2 b508) b539 (neg2 b102) (neg2 b17) (neg2 b69)
  have b329 : ¬ v 329 := u6x0 (d13692 v h) b59 b1 b2 b540 (neg2 b69)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  exact u4x4 (d10417 v h) b60 b414 b413 b411

theorem d14100 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 35 ∨ ¬ v 24 ∨ ¬ v 508 ∨ v 333 ∨ v 3 ∨ v 411 ∨ ¬ v 18 ∨ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 118 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b59 : ¬ v 59 := u3x1 h.g29.c2553 (neg2 b508) b33
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b612 : ¬ v 612 := u3x0 (d13544 v h) (neg2 b508) (neg2 b476)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b539 : ¬ v 539 := u4x0 (d11399 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b330 : ¬ v 330 := u2x0 h.g19.c1710 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b15 : ¬ v 15 := u14x0 (d14099 v h) b540 b35 (neg2 b24) b612 (neg2 b508) b3 b411 (neg2 b18) (neg2 b102) b444 b33 (neg2 b17) (neg2 b69)
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b9 : v 9 := u6x4 (d9880 v h) b81 (neg2 b57) b248 b249 b247
  have b213 : v 213 := u6x3 (d9856 v h) b80 (neg2 b57) b7 b212 b214
  have b94 : v 94 := u2x1 h.g12.c1064 (neg2 b213)
  have b26 : v 26 := u3x2 h.g9.c770 (neg2 b138) (neg2 b94)
  have b25 : ¬ v 25 := u4x2 (d9475 v h) (neg2 b17) (neg2 b138) (neg2 b94)
  have b2 : ¬ v 2 := u11x5 (d12767 v h) (neg2 b17) (neg2 b26) (neg2 b476) b540 (neg2 b101) b20 b223 (neg2 b18) (neg2 b73) (neg2 b69)
  have b11 : v 11 := u7x0 (d13696 v h) b3 b2 b540 b373 b539 (neg2 b69)
  have b281 : ¬ v 281 := u13x2 (d13711 v h) b33 b540 b2 b3 b35 b444 b612 (neg2 b508) b539 (neg2 b102) (neg2 b17) (neg2 b69)
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b117 : ¬ v 117 := u2x0 h.g7.c677 b30
  have b331 : v 331 := u15x2 (d13697 v h) b413 b35 b3 b2 b333 (neg2 b138) b373 b444 b330 b612 (neg2 b18) (neg2 b102) (neg2 b17) (neg2 b69)
  have b58 : v 58 := u6x0 (d9793 v h) (neg2 b74) b119 b117 b25 b118
  exact u3x3 h.g19.c1723 (neg2 b331) (neg2 b58) b2

theorem d14101 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ ¬ v 10 ∨ ¬ v 9 ∨ ¬ v 2 ∨ ¬ v 7 ∨ v 35 ∨ v 157 ∨ v 575 ∨ ¬ v 18 ∨ v 20 ∨ ¬ v 62 ∨ v 5 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b194 : ¬ v 194 := u2x0 h.g11.c971 b100
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b360 : ¬ v 360 := u2x0 h.g22.c1936 (neg2 b62)
  have b312 : ¬ v 312 := u2x0 h.g18.c1564 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b178 : v 178 := u6x5 (d9832 v h) b79 (neg2 b57) b179 b177 b5
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b39 : ¬ v 39 := u4x3 h.g1.c105 (neg2 b7) (neg2 b13) (neg2 b36)
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  have b14 : ¬ v 14 := u4x3 h.g0.c24 (neg2 b9) (neg2 b13) (neg2 b10)
  have b158 : ¬ v 158 := u2x0 h.g9.c832 b39
  have b193 : ¬ v 193 := u2x0 h.g11.c970 b39
  have b364 : ¬ v 364 := u3x0 h.g22.c1975 (neg2 b102) b39
  have b316 : ¬ v 316 := u3x0 h.g18.c1603 (neg2 b102) b39
  have b78 : v 78 := u6x0 (d9820 v h) (neg2 b75) b158 b159 b157 b34
  have b192 : v 192 := u6x5 (d9844 v h) b79 (neg2 b75) b193 b194 b35
  have b313 : ¬ v 313 := u3x0 h.g18.c1578 (neg2 b78) b14
  have b361 : ¬ v 361 := u3x0 h.g22.c1950 (neg2 b78) b14
  have b86 : v 86 := u2x1 h.g11.c965 (neg2 b192)
  have b311 : ¬ v 311 := u6x5 (d10053 v h) b23 (neg2 b86) b316 b312 b313
  have b359 : ¬ v 359 := u6x3 (d10110 v h) b23 (neg2 b86) b364 b361 b360
  have b578 : v 578 := u5x2 (d10199 v h) b311 b576 b575 (neg2 b93)
  exact u2x2 h.g35.c3073 (neg2 b578) b359

theorem d14102 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 35 ∨ v 339 ∨ v 291 ∨ v 19 ∨ v 443 ∨ ¬ v 102 ∨ v 444 ∨ ¬ v 62 ∨ v 5 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b289 : ¬ v 289 := u3x0 h.g16.c1398 (neg2 b79) b19
  have b337 : ¬ v 337 := u3x0 h.g20.c1770 (neg2 b79) b19
  exact u12x12 (d14086 v h) b35 (neg2 b102) b444 b443 b339 b291 b337 b289 b336 b288 b5 (neg2 b84)

theorem d14103 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 11 ∨ v 158 ∨ ¬ v 7 ∨ v 373 ∨ v 279 ∨ v 327 ∨ v 157 ∨ v 3 ∨ ¬ v 18 ∨ v 328 ∨ v 280 ∨ v 159 ∨ ¬ v 36 ∨ ¬ v 62 ∨ ¬ v 17 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inl z))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b279 : ¬ v 279 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b327 : ¬ v 327 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b324 : ¬ v 324 := u2x0 h.g19.c1665 (neg2 b62)
  have b276 : ¬ v 276 := u2x0 h.g14.c1293 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b78 : v 78 := u6x0 (d9820 v h) (neg2 b75) b158 b159 b157 b34
  have b380 : v 380 := u2x0 h.g30.c2655 (neg2 b78)
  have b277 : ¬ v 277 := u3x0 h.g15.c1307 (neg2 b78) b3
  have b325 : ¬ v 325 := u3x0 h.g19.c1679 (neg2 b78) b3
  have b275 : ¬ v 275 := u7x6 (d10008 v h) (neg2 b84) b1 b280 b277 b276 b279
  have b323 : ¬ v 323 := u7x6 (d10064 v h) (neg2 b84) b1 b328 b325 b324 b327
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  exact u5x5 (d10303 v h) b11 (neg2 b380) b374 b375 b373

theorem d14104 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 21 ∨ v 8 ∨ v 19 ∨ ¬ v 378 ∨ ¬ v 18 ∨ v 20 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b476 : v 476 := u5x0 (d14093 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b508 : v 508 := u9x2 (d13753 v h) b575 b21 b576 b19 b443 b444 b507 (neg2 b93)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b259 : v 259 := u6x2 (d9888 v h) b81 (neg2 b73) b21 b257 b258
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b59 : ¬ v 59 := u3x1 h.g29.c2553 (neg2 b508) b33
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b612 : ¬ v 612 := u3x0 (d13544 v h) (neg2 b508) (neg2 b476)
  have b3 : ¬ v 3 := u10x0 (d14098 v h) b8 b19 (neg2 b378) (neg2 b18) b20 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b279 : ¬ v 279 := u3x0 h.g15.c1321 (neg2 b92) b3
  have b327 : ¬ v 327 := u3x0 h.g19.c1693 (neg2 b92) b3
  have b333 : ¬ v 333 := u3x0 (d11516 v h) (neg2 b6) (neg2 b138)
  have b157 : ¬ v 157 := u2x0 h.g9.c827 b85
  have b571 : ¬ v 571 := u3x0 h.g34.c3011 (neg2 b378) b8
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b572 : ¬ v 572 := u3x0 h.g34.c3020 (neg2 b62) b8
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b539 : ¬ v 539 := u4x0 (d11399 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b194 : ¬ v 194 := u2x0 h.g11.c971 b100
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b5 : ¬ v 5 := u4x0 (d13879 v h) (neg2 b6) (neg2 b17) (neg2 b69)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b7 : v 7 := u14x0 (d14100 v h) b35 (neg2 b24) (neg2 b508) b333 b3 b411 (neg2 b18) b20 (neg2 b476) b33 b118 (neg2 b17) (neg2 b69)
  have b79 : ¬ v 79 := u11x0 (d14102 v h) b35 b339 b291 b19 b443 (neg2 b102) b444 (neg2 b62) b5 (neg2 b84)
  have b178 : v 178 := u6x5 (d9832 v h) b79 (neg2 b57) b179 b177 b5
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b39 : ¬ v 39 := u4x3 h.g1.c105 (neg2 b7) (neg2 b13) (neg2 b36)
  have b158 : ¬ v 158 := u2x0 h.g9.c832 b39
  have b193 : ¬ v 193 := u2x0 h.g11.c970 b39
  have b192 : v 192 := u6x5 (d9844 v h) b79 (neg2 b75) b193 b194 b35
  have b38 : v 38 := u2x1 h.g11.c967 (neg2 b192)
  have b11 : ¬ v 11 := u4x1 h.g1.c104 (neg2 b7) (neg2 b36) (neg2 b38)
  have b2 : ¬ v 2 := u17x0 (d14103 v h) b11 b158 (neg2 b7) b373 b279 b327 b157 b3 (neg2 b18) b328 b280 b159 (neg2 b36) (neg2 b62) (neg2 b17) (neg2 b84)
  have b413 : v 413 := u14x0 (d13710 v h) b2 b3 b575 b19 b35 (neg2 b7) b444 b576 b612 (neg2 b476) b539 b208 (neg2 b69)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b275 : ¬ v 275 := u3x1 h.g24.c2183 (neg2 b413) b3
  have b385 : ¬ v 385 := u2x0 h.g23.c2077 (neg2 b281)
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b386 : v 386 := u5x3 (d9714 v h) b59 (neg2 b376) b385 b2
  have b390 : v 390 := u5x2 (d9716 v h) b59 (neg2 b377) b5 b389
  have b50 : v 50 := u2x1 h.g23.c2081 (neg2 b386)
  have b323 : v 323 := u2x1 h.g23.c2079 (neg2 b386)
  have b51 : v 51 := u2x1 h.g23.c2092 (neg2 b390)
  have b574 : ¬ v 574 := u3x0 h.g34.c3033 (neg2 b323) b3
  have b4 : ¬ v 4 := u4x0 h.g3.c288 (neg2 b6) (neg2 b50) (neg2 b51)
  exact u6x6 (d10197 v h) (neg2 b281) b4 b574 b572 b571 (neg2 b92)

theorem d14105 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 7 ∨ ¬ v 24 ∨ ¬ v 138 ∨ ¬ v 18 ∨ v 20 ∨ ¬ v 476 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b26 : ¬ v 26 := u11x1 (d12767 v h) (neg2 b17) (neg2 b476) b540 (neg2 b101) (neg2 b2) b20 b223 (neg2 b18) (neg2 b73) (neg2 b69)
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b94 : ¬ v 94 := u3x1 h.g9.c770 (neg2 b138) b26
  have b213 : v 213 := u6x3 (d9856 v h) b80 (neg2 b57) b7 b212 b214
  exact u2x2 h.g12.c1064 (neg2 b213) b94

theorem d14106 (v : Nat → Prop) (h : Inputs v) : v 1 ∨ v 2 ∨ v 540 ∨ v 59 ∨ v 411 ∨ v 539 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : ¬ v 1 := fun z => rejected (Or.inl z)
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b329 : ¬ v 329 := u6x0 (d13692 v h) b59 b1 b2 b540 (neg2 b69)
  have b281 : ¬ v 281 := u7x0 (d13693 v h) b59 b1 b2 b540 b539 (neg2 b69)
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  exact u4x4 (d10417 v h) b60 b414 b413 b411

theorem d14107 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 35 ∨ ¬ v 24 ∨ v 59 ∨ v 81 ∨ v 3 ∨ v 411 ∨ ¬ v 18 ∨ v 20 ∨ ¬ v 476 ∨ v 118 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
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
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b366 : ¬ v 366 := u2x0 h.g22.c1982 (neg2 b62)
  have b318 : ¬ v 318 := u2x0 h.g18.c1610 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b2 : ¬ v 2 := u9x0 (d14105 v h) b7 (neg2 b24) (neg2 b138) (neg2 b18) b20 (neg2 b476) (neg2 b17) (neg2 b69)
  have b11 : v 11 := u7x0 (d13696 v h) b3 b2 b540 b373 b539 (neg2 b69)
  have b1 : v 1 := u7x0 (d14106 v h) b2 b540 b59 b411 b539 (neg2 b69)
  have b15 : ¬ v 15 := u4x1 h.g0.c35 (neg2 b1) (neg2 b17) (neg2 b24)
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b213 : v 213 := u6x3 (d9856 v h) b80 (neg2 b57) b7 b212 b214
  have b94 : v 94 := u2x1 h.g12.c1064 (neg2 b213)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b26 : v 26 := u3x2 h.g9.c770 (neg2 b138) (neg2 b94)
  have b25 : ¬ v 25 := u4x2 (d9475 v h) (neg2 b17) (neg2 b138) (neg2 b94)
  have b28 : ¬ v 28 := u4x1 h.g5.c434 (neg2 b27) (neg2 b35) (neg2 b36)
  have b95 : ¬ v 95 := u4x0 (d10461 v h) (neg2 b26) (neg2 b27) (neg2 b138)
  have b32 : ¬ v 32 := u4x3 h.g3.c321 (neg2 b18) (neg2 b24) (neg2 b26)
  have b607 : ¬ v 607 := u2x0 (d8418 v h) b25
  have b608 : ¬ v 608 := u3x0 h.g38.c3399 (neg2 b62) b28
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b321 : ¬ v 321 := u3x0 h.g18.c1640 (neg2 b94) b32
  have b369 : ¬ v 369 := u3x0 h.g22.c2012 (neg2 b94) b32
  have b9 : v 9 := u6x4 (d9880 v h) b81 (neg2 b57) b248 b249 b247
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b117 : ¬ v 117 := u2x0 h.g7.c677 b30
  have b58 : v 58 := u6x0 (d9793 v h) (neg2 b74) b119 b117 b25 b118
  have b367 : ¬ v 367 := u3x0 h.g22.c1995 (neg2 b58) b15
  have b319 : ¬ v 319 := u3x0 h.g18.c1623 (neg2 b58) b15
  have b365 : ¬ v 365 := u6x2 (d10115 v h) b15 (neg2 b84) b367 b366 b369
  have b317 : ¬ v 317 := u6x2 (d10059 v h) b15 (neg2 b84) b318 b319 b321
  have b610 : ¬ v 610 := u2x0 h.g38.c3411 b365
  exact u5x5 (d10263 v h) b317 b610 b608 (neg2 b101) b607

theorem d14108 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ v 27 ∨ ¬ v 9 ∨ ¬ v 2 ∨ ¬ v 7 ∨ v 373 ∨ v 279 ∨ v 327 ∨ v 157 ∨ v 3 ∨ ¬ v 18 ∨ v 328 ∨ v 280 ∨ v 159 ∨ ¬ v 29 ∨ ¬ v 36 ∨ v 189 ∨ v 179 ∨ ¬ v 62 ∨ v 5 ∨ ¬ v 17 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b279 : ¬ v 279 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b327 : ¬ v 327 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b178 : v 178 := u6x5 (d9832 v h) b79 (neg2 b57) b179 b177 b5
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b39 : ¬ v 39 := u4x3 h.g1.c105 (neg2 b7) (neg2 b13) (neg2 b36)
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b158 : ¬ v 158 := u2x0 h.g9.c832 b39
  have b188 : ¬ v 188 := u2x0 h.g11.c956 b31
  have b11 : v 11 := u17x1 (d14103 v h) (neg2 b2) b158 (neg2 b7) b373 b279 b327 b157 b3 (neg2 b18) b328 b280 b159 (neg2 b36) (neg2 b62) (neg2 b17) (neg2 b84)
  have b187 : v 187 := u6x4 (d9841 v h) b79 (neg2 b74) b189 b188 b27
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  exact u2x2 h.g11.c953 (neg2 b187) b30

theorem d14109 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 9 ∨ ¬ v 2 ∨ ¬ v 7 ∨ v 373 ∨ v 279 ∨ v 327 ∨ v 157 ∨ v 3 ∨ v 339 ∨ v 291 ∨ v 19 ∨ v 443 ∨ ¬ v 18 ∨ v 328 ∨ v 280 ∨ v 159 ∨ ¬ v 29 ∨ ¬ v 101 ∨ ¬ v 36 ∨ v 189 ∨ v 179 ∨ v 444 ∨ ¬ v 62 ∨ v 5 ∨ ¬ v 17 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b279 : ¬ v 279 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b327 : ¬ v 327 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))))))
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b79 : v 79 := u22x0 (d14108 v h) b27 (neg2 b9) (neg2 b2) (neg2 b7) b373 b279 b327 b157 b3 (neg2 b18) b328 b280 b159 (neg2 b29) (neg2 b36) b189 b179 (neg2 b62) b5 (neg2 b17) (neg2 b84)
  have b289 : ¬ v 289 := u3x0 h.g16.c1398 (neg2 b79) b19
  have b337 : ¬ v 337 := u3x0 h.g20.c1770 (neg2 b79) b19
  have b287 : ¬ v 287 := u7x6 (d10023 v h) b5 (neg2 b84) b292 b291 b289 b288
  have b335 : ¬ v 335 := u7x4 (d10079 v h) b5 (neg2 b84) b340 b337 b339 b336
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  exact u4x4 (d10342 v h) b335 b445 b443 b444

theorem d14110 (v : Nat → Prop) (h : Inputs v) : v 158 ∨ ¬ v 2 ∨ ¬ v 7 ∨ v 373 ∨ v 279 ∨ v 327 ∨ v 157 ∨ v 3 ∨ ¬ v 18 ∨ v 328 ∨ v 280 ∨ v 159 ∨ v 124 ∨ ¬ v 36 ∨ ¬ v 62 ∨ v 33 ∨ v 123 ∨ ¬ v 17 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : ¬ v 158 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b279 : ¬ v 279 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b327 : ¬ v 327 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b324 : ¬ v 324 := u2x0 h.g19.c1665 (neg2 b62)
  have b276 : ¬ v 276 := u2x0 h.g14.c1293 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b11 : v 11 := u17x1 (d14103 v h) (neg2 b2) b158 (neg2 b7) b373 b279 b327 b157 b3 (neg2 b18) b328 b280 b159 (neg2 b36) (neg2 b62) (neg2 b17) (neg2 b84)
  have b78 : v 78 := u6x0 (d9820 v h) (neg2 b75) b158 b159 b157 b34
  have b38 : ¬ v 38 := u4x3 h.g1.c104 (neg2 b7) (neg2 b11) (neg2 b36)
  have b277 : ¬ v 277 := u3x0 h.g15.c1307 (neg2 b78) b3
  have b325 : ¬ v 325 := u3x0 h.g19.c1679 (neg2 b78) b3
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  have b275 : ¬ v 275 := u7x6 (d10008 v h) (neg2 b84) b1 b280 b277 b276 b279
  have b323 : ¬ v 323 := u7x6 (d10064 v h) (neg2 b84) b1 b328 b325 b324 b327
  have b58 : v 58 := u6x0 (d9796 v h) (neg2 b75) b124 b33 b123 b122
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  exact u3x3 (d9261 v h) (neg2 b58) b375 b374

theorem d14111 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 7 ∨ ¬ v 35 ∨ ¬ v 24 ∨ v 373 ∨ v 81 ∨ v 3 ∨ v 19 ∨ ¬ v 378 ∨ ¬ v 18 ∨ v 20 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b279 : ¬ v 279 := u3x0 h.g15.c1321 (neg2 b92) b3
  have b327 : ¬ v 327 := u3x0 h.g19.c1693 (neg2 b92) b3
  have b157 : ¬ v 157 := u2x0 h.g9.c827 b85
  have b152 : ¬ v 152 := u2x0 h.g9.c813 b85
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b476 : v 476 := u5x0 (d14093 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b360 : ¬ v 360 := u2x0 h.g22.c1936 (neg2 b62)
  have b312 : ¬ v 312 := u2x0 h.g18.c1564 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b5 : ¬ v 5 := u4x0 (d13879 v h) (neg2 b6) (neg2 b17) (neg2 b69)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b95 : ¬ v 95 := u3x1 h.g9.c771 (neg2 b138) b34
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b9 : v 9 := u6x4 (d9880 v h) b81 (neg2 b57) b248 b249 b247
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b27 : v 27 := u27x0 (d14109 v h) (neg2 b9) (neg2 b2) (neg2 b7) b373 b279 b327 b157 b3 b339 b291 b19 b443 (neg2 b18) b328 b280 b159 (neg2 b29) (neg2 b101) (neg2 b36) b189 b179 b444 (neg2 b62) b5 (neg2 b17) (neg2 b84)
  have b158 : v 158 := u19x0 (d14110 v h) (neg2 b2) (neg2 b7) b373 b279 b327 b157 b3 (neg2 b18) b328 b280 b159 b124 (neg2 b36) (neg2 b62) b33 b123 (neg2 b17) (neg2 b84)
  have b39 : v 39 := u2x1 h.g9.c832 (neg2 b158)
  have b14 : ¬ v 14 := u4x1 h.g2.c241 (neg2 b6) (neg2 b35) (neg2 b39)
  have b31 : ¬ v 31 := u4x1 h.g5.c437 (neg2 b27) (neg2 b35) (neg2 b39)
  have b13 : ¬ v 13 := u4x1 h.g1.c105 (neg2 b7) (neg2 b36) (neg2 b39)
  have b153 : ¬ v 153 := u2x0 h.g9.c818 b31
  have b316 : ¬ v 316 := u3x0 h.g18.c1602 (neg2 b101) b31
  have b364 : ¬ v 364 := u3x0 h.g22.c1974 (neg2 b101) b31
  have b78 : v 78 := u6x0 (d9817 v h) (neg2 b74) b154 b153 b152 b26
  have b313 : ¬ v 313 := u3x0 h.g18.c1578 (neg2 b78) b14
  have b361 : ¬ v 361 := u3x0 h.g22.c1950 (neg2 b78) b14
  have b311 : ¬ v 311 := u6x5 (d10050 v h) b13 (neg2 b84) b316 b312 b313
  have b359 : ¬ v 359 := u6x3 (d10106 v h) b13 (neg2 b84) b364 b361 b360
  have b578 : v 578 := u5x2 (d10199 v h) b311 b576 b575 (neg2 b93)
  exact u2x2 h.g35.c3073 (neg2 b578) b359

theorem d14112 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 340 ∨ v 292 ∨ v 339 ∨ v 291 ∨ v 19 ∨ v 443 ∨ v 444 ∨ ¬ v 62 ∨ v 5 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inl z))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b289 : ¬ v 289 := u3x0 h.g16.c1398 (neg2 b79) b19
  have b337 : ¬ v 337 := u3x0 h.g20.c1770 (neg2 b79) b19
  have b287 : ¬ v 287 := u7x6 (d10023 v h) b5 (neg2 b84) b292 b291 b289 b288
  have b335 : ¬ v 335 := u7x4 (d10079 v h) b5 (neg2 b84) b340 b337 b339 b336
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  exact u4x4 (d10342 v h) b335 b445 b443 b444

theorem d14113 (v : Nat → Prop) (h : Inputs v) : ¬ v 540 ∨ ¬ v 13 ∨ v 79 ∨ v 27 ∨ ¬ v 35 ∨ ¬ v 508 ∨ ¬ v 92 ∨ v 3 ∨ v 547 ∨ ¬ v 29 ∨ v 189 ∨ v 548 ∨ ¬ v 476 ∨ v 108 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b540 : v 540 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b108 : ¬ v 108 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b354 : ¬ v 354 := u2x0 h.g21.c1890 (neg2 b62)
  have b306 : ¬ v 306 := u2x0 h.g17.c1518 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b64 : v 64 := u2x1 h.g31.c2677 (neg2 b540)
  have b58 : ¬ v 58 := u2x1 h.g31.c2678 (neg2 b540)
  have b9 : v 9 := u3x2 h.g31.c2683 (neg2 b540) (neg2 b63)
  have b307 : ¬ v 307 := u2x0 h.g17.c1530 (neg2 b64)
  have b355 : ¬ v 355 := u2x0 h.g21.c1902 (neg2 b64)
  have b30 : v 30 := u3x2 h.g28.c2431 (neg2 b476) (neg2 b64)
  have b38 : v 38 := u3x2 h.g29.c2557 (neg2 b508) (neg2 b64)
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b11 : ¬ v 11 := u4x1 h.g0.c79 (neg2 b9) (neg2 b29) (neg2 b30)
  have b12 : ¬ v 12 := u4x1 h.g2.c240 (neg2 b6) (neg2 b35) (neg2 b38)
  have b188 : ¬ v 188 := u2x0 h.g11.c956 b31
  have b107 : ¬ v 107 := u2x0 h.g7.c649 b12
  have b187 : v 187 := u6x4 (d9841 v h) b79 (neg2 b74) b189 b188 b27
  have b109 : v 109 := u6x2 (d9784 v h) b58 (neg2 b72) b108 b3 b107
  have b86 : v 86 := u2x1 h.g11.c951 (neg2 b187)
  have b98 : v 98 := u2x1 h.g7.c653 (neg2 b109)
  have b358 : ¬ v 358 := u3x0 h.g21.c1925 (neg2 b98) b11
  have b310 : ¬ v 310 := u3x0 h.g17.c1553 (neg2 b98) b11
  have b353 : ¬ v 353 := u6x4 (d10104 v h) b12 (neg2 b92) b354 b355 b358
  have b305 : ¬ v 305 := u6x3 (d10047 v h) b12 (neg2 b92) b310 b307 b306
  have b550 : ¬ v 550 := u2x0 h.g32.c2776 b353
  exact u5x5 (d10143 v h) b305 (neg2 b86) b548 b547 b550

theorem d14114 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 2 ∨ ¬ v 7 ∨ ¬ v 35 ∨ ¬ v 508 ∨ v 3 ∨ v 19 ∨ ¬ v 378 ∨ v 539 ∨ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 5 ∨ ¬ v 6 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b59 : ¬ v 59 := u3x1 h.g29.c2553 (neg2 b508) b33
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b547 : ¬ v 547 := u3x0 h.g31.c2755 (neg2 b378) b20
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b548 : ¬ v 548 := u3x0 h.g32.c2764 (neg2 b62) b20
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b108 : ¬ v 108 := u2x0 h.g7.c650 b91
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b79 : ¬ v 79 := u11x0 (d14112 v h) b340 b292 b339 b291 b19 b443 b444 (neg2 b62) b5 (neg2 b84)
  have b178 : v 178 := u6x5 (d9832 v h) b79 (neg2 b57) b179 b177 b5
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b540 : ¬ v 540 := u15x0 (d14113 v h) (neg2 b13) b79 b27 (neg2 b35) (neg2 b508) (neg2 b92) b3 b547 (neg2 b29) b189 b548 (neg2 b476) b108 (neg2 b6)
  have b11 : v 11 := u7x0 (d13696 v h) b3 b2 b540 b373 b539 (neg2 b69)
  have b38 : ¬ v 38 := u4x3 h.g1.c104 (neg2 b7) (neg2 b11) (neg2 b36)
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  have b58 : v 58 := u6x0 (d9796 v h) (neg2 b75) b124 b33 b123 b122
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b335 : ¬ v 335 := u7x4 (d10079 v h) b5 (neg2 b84) b340 b337 b339 b336
  have b287 : ¬ v 287 := u7x6 (d10023 v h) b5 (neg2 b84) b292 b291 b289 b288
  have b445 : v 445 := u4x1 (d10342 v h) b335 b443 b444
  exact u2x2 h.g26.c2308 (neg2 b445) b287

theorem d14115 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ ¬ v 27 ∨ ¬ v 35 ∨ ¬ v 508 ∨ ¬ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b30 : v 30 := u3x2 h.g28.c2431 (neg2 b476) (neg2 b64)
  have b38 : v 38 := u3x2 h.g29.c2557 (neg2 b508) (neg2 b64)
  exact u4x4 h.g5.c436 (neg2 b27) (neg2 b30) (neg2 b35) (neg2 b38)

theorem d14116 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ v 319 ∨ v 367 ∨ v 15 ∨ v 40 ∨ v 608 ∨ v 607 ∨ ¬ v 101 ∨ ¬ v 62 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b319 : ¬ v 319 := fun z => rejected (Or.inr (Or.inl z))
  have b367 : ¬ v 367 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b607 : ¬ v 607 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b366 : ¬ v 366 := u2x0 h.g22.c1982 (neg2 b62)
  have b318 : ¬ v 318 := u2x0 h.g18.c1610 (neg2 b62)
  have b369 : ¬ v 369 := u3x0 h.g22.c2013 (neg2 b95) b40
  have b321 : ¬ v 321 := u3x0 h.g18.c1641 (neg2 b95) b40
  have b365 : ¬ v 365 := u6x2 (d10115 v h) b15 (neg2 b84) b367 b366 b369
  have b317 : ¬ v 317 := u6x2 (d10059 v h) b15 (neg2 b84) b318 b319 b321
  have b610 : ¬ v 610 := u2x0 h.g38.c3411 b365
  exact u5x5 (d10263 v h) b317 b610 b608 (neg2 b101) b607

theorem d14117 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 331 ∨ v 283 ∨ v 2 ∨ v 333 ∨ v 285 ∨ v 411 ∨ ¬ v 101 ∨ ¬ v 62 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inl z))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b285 : ¬ v 285 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b330 : ¬ v 330 := u2x0 h.g19.c1710 (neg2 b62)
  have b282 : ¬ v 282 := u2x0 h.g15.c1338 (neg2 b62)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b334 : ¬ v 334 := u3x0 h.g19.c1747 (neg2 b101) b26
  have b286 : ¬ v 286 := u3x0 h.g15.c1375 (neg2 b101) b26
  have b329 : ¬ v 329 := u7x4 (d10073 v h) (neg2 b84) b2 b334 b331 b333 b330
  have b281 : ¬ v 281 := u7x2 (d10017 v h) (neg2 b84) b2 b286 b283 b282 b285
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  exact u4x4 (d10417 v h) b60 b414 b413 b411

theorem d14118 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 8 ∨ v 19 ∨ ¬ v 378 ∨ ¬ v 18 ∨ v 20 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b3 : ¬ v 3 := u10x0 (d14098 v h) b8 b19 (neg2 b378) (neg2 b18) b20 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b333 : ¬ v 333 := u3x0 (d11516 v h) (neg2 b6) (neg2 b138)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b285 : ¬ v 285 := u3x0 (d12426 v h) (neg2 b138) (neg2 b173)
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b539 : ¬ v 539 := u4x0 (d11399 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b476 : v 476 := u5x0 (d14093 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b330 : ¬ v 330 := u2x0 h.g19.c1710 (neg2 b62)
  have b282 : ¬ v 282 := u2x0 h.g15.c1338 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b5 : ¬ v 5 := u4x0 (d13879 v h) (neg2 b6) (neg2 b17) (neg2 b69)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b508 : v 508 := u9x2 (d13753 v h) b575 b21 b576 b19 b443 b444 b507 (neg2 b93)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b59 : ¬ v 59 := u3x1 h.g29.c2553 (neg2 b508) b33
  have b259 : v 259 := u6x2 (d9888 v h) b81 (neg2 b73) b21 b257 b258
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b35 : v 35 := u11x0 (d14104 v h) b21 b8 b19 (neg2 b378) (neg2 b18) b20 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b7 : v 7 := u13x0 (d14107 v h) (neg2 b35) (neg2 b24) b59 b81 b3 b411 (neg2 b18) b20 (neg2 b476) b118 (neg2 b17) (neg2 b69)
  have b2 : ¬ v 2 := u15x0 (d14111 v h) (neg2 b7) (neg2 b35) (neg2 b24) b373 b81 b3 b19 (neg2 b378) (neg2 b18) b20 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b27 : v 27 := u15x0 (d14114 v h) b2 (neg2 b7) (neg2 b35) (neg2 b508) b3 b19 (neg2 b378) b539 b20 (neg2 b476) b33 b5 (neg2 b6) (neg2 b69)
  have b64 : ¬ v 64 := u5x0 (d14115 v h) (neg2 b27) (neg2 b35) (neg2 b508) (neg2 b476)
  have b540 : ¬ v 540 := u2x0 h.g31.c2677 b64
  have b11 : v 11 := u7x0 (d13696 v h) b3 b2 b540 b373 b539 (neg2 b69)
  have b38 : ¬ v 38 := u4x3 h.g1.c104 (neg2 b7) (neg2 b11) (neg2 b36)
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  have b58 : v 58 := u6x0 (d9796 v h) (neg2 b75) b124 b33 b123 b122
  have b283 : ¬ v 283 := u3x0 h.g15.c1351 (neg2 b58) b2
  have b331 : ¬ v 331 := u3x0 h.g19.c1723 (neg2 b58) b2
  have b26 : v 26 := u10x0 (d14117 v h) b331 b283 b2 b333 b285 b411 (neg2 b101) (neg2 b62) (neg2 b69)
  have b34 : ¬ v 34 := u4x2 h.g5.c428 (neg2 b26) (neg2 b27) (neg2 b35)
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b281 : ¬ v 281 := u7x2 (d10017 v h) (neg2 b84) b2 b286 b283 b282 b285
  have b329 : ¬ v 329 := u7x4 (d10073 v h) (neg2 b84) b2 b334 b331 b333 b330
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  exact u4x4 (d10417 v h) b60 b414 b413 b411

theorem d14119 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 35 ∨ ¬ v 21 ∨ v 333 ∨ v 3 ∨ v 411 ∨ ¬ v 18 ∨ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 118 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b94 : ¬ v 94 := u3x1 h.g9.c770 (neg2 b138) b26
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b539 : ¬ v 539 := u4x0 (d11399 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b508 : ¬ v 508 := u14x3 (d14100 v h) b7 b35 (neg2 b24) b333 b3 b411 (neg2 b18) b20 (neg2 b476) b33 b118 (neg2 b17) (neg2 b69)
  have b2 : ¬ v 2 := u9x0 (d14105 v h) b7 (neg2 b24) (neg2 b138) (neg2 b18) b20 (neg2 b476) (neg2 b17) (neg2 b69)
  exact u12x12 (d13684 v h) b7 b2 (neg2 b24) b80 b213 (neg2 b21) (neg2 b62) b508 b539 b507 (neg2 b17) (neg2 b69)

theorem d14120 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 21 ∨ v 333 ∨ v 3 ∨ v 411 ∨ v 19 ∨ ¬ v 378 ∨ ¬ v 18 ∨ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 5 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b32 : ¬ v 32 := u4x3 h.g4.c333 (neg2 b21) (neg2 b24) (neg2 b29)
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b608 : ¬ v 608 := u2x0 h.g38.c3394 b66
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b607 : ¬ v 607 := u3x0 h.g38.c3388 (neg2 b376) b26
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b279 : ¬ v 279 := u3x0 h.g15.c1321 (neg2 b92) b3
  have b327 : ¬ v 327 := u3x0 h.g19.c1693 (neg2 b92) b3
  have b157 : ¬ v 157 := u2x0 h.g9.c827 b85
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b539 : ¬ v 539 := u4x0 (d11399 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b79 : ¬ v 79 := u11x0 (d14102 v h) b35 b339 b291 b19 b443 (neg2 b102) b444 (neg2 b62) b5 (neg2 b84)
  have b178 : v 178 := u6x5 (d9832 v h) b79 (neg2 b57) b179 b177 b5
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b7 : v 7 := u13x0 (d14119 v h) b35 (neg2 b21) b333 b3 b411 (neg2 b18) b20 (neg2 b476) b33 b118 (neg2 b17) (neg2 b69)
  have b39 : ¬ v 39 := u4x3 h.g1.c105 (neg2 b7) (neg2 b13) (neg2 b36)
  have b158 : ¬ v 158 := u2x0 h.g9.c832 b39
  have b2 : ¬ v 2 := u19x1 (d14110 v h) b158 (neg2 b7) b373 b279 b327 b157 b3 (neg2 b18) b328 b280 b159 b124 (neg2 b36) (neg2 b62) b33 b123 (neg2 b17) (neg2 b84)
  have b413 : v 413 := u14x0 (d13710 v h) b2 b3 b575 b19 b35 (neg2 b7) b444 b576 b612 (neg2 b476) b539 b208 (neg2 b69)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b385 : ¬ v 385 := u2x0 h.g23.c2077 (neg2 b281)
  have b610 : v 610 := u6x2 (d10269 v h) (neg2 b281) b26 b608 (neg2 b101) b607
  have b386 : v 386 := u5x3 (d9714 v h) b59 (neg2 b376) b385 b2
  have b323 : ¬ v 323 := u3x1 h.g38.c3412 (neg2 b610) b25
  exact u2x2 h.g23.c2079 (neg2 b386) b323

theorem d14121 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 35 ∨ ¬ v 21 ∨ v 3 ∨ v 411 ∨ ¬ v 18 ∨ v 20 ∨ ¬ v 476 ∨ v 507 ∨ v 118 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b94 : ¬ v 94 := u3x1 h.g9.c770 (neg2 b138) b26
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b539 : ¬ v 539 := u4x0 (d11399 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b2 : ¬ v 2 := u9x0 (d14105 v h) b7 (neg2 b24) (neg2 b138) (neg2 b18) b20 (neg2 b476) (neg2 b17) (neg2 b69)
  have b81 : v 81 := u13x4 (d14107 v h) b7 (neg2 b35) (neg2 b24) b59 b3 b411 (neg2 b18) b20 (neg2 b476) b118 (neg2 b17) (neg2 b69)
  have b508 : v 508 := u12x7 (d13684 v h) b7 b2 (neg2 b24) b80 b213 (neg2 b21) (neg2 b62) b539 b507 (neg2 b17) (neg2 b69)
  exact u2x2 h.g29.c2552 (neg2 b508) (neg2 b81)

theorem d14122 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 8 ∨ v 19 ∨ ¬ v 378 ∨ ¬ v 18 ∨ v 20 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b5 : ¬ v 5 := u4x0 (d13879 v h) (neg2 b6) (neg2 b17) (neg2 b69)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b476 : v 476 := u5x0 (d14093 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b3 : ¬ v 3 := u10x0 (d14098 v h) b8 b19 (neg2 b378) (neg2 b18) b20 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b21 : v 21 := u10x0 (d14118 v h) b8 b19 (neg2 b378) (neg2 b18) b20 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b333 : ¬ v 333 := u3x0 (d11516 v h) (neg2 b6) (neg2 b138)
  have b35 : v 35 := u14x0 (d14120 v h) (neg2 b21) b333 b3 b411 b19 (neg2 b378) (neg2 b18) b20 (neg2 b476) b33 b5 (neg2 b17) (neg2 b69)
  have b7 : v 7 := u12x0 (d14121 v h) (neg2 b35) (neg2 b21) b3 b411 (neg2 b18) b20 (neg2 b476) b507 b118 (neg2 b17) (neg2 b69)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b571 : ¬ v 571 := u3x0 h.g34.c3011 (neg2 b378) b8
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b218 : ¬ v 218 := u2x0 h.g12.c1079 (neg2 b92)
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b219 : v 219 := u6x3 (d9860 v h) b80 (neg2 b72) b218 b8 b217
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b10 : ¬ v 10 := u4x0 h.g2.c193 (neg2 b16) (neg2 b21) (neg2 b24)
  have b572 : ¬ v 572 := u3x0 h.g34.c3020 (neg2 b62) b8
  have b4 : ¬ v 4 := u4x0 h.g2.c181 (neg2 b16) (neg2 b18) (neg2 b24)
  have b347 : ¬ v 347 := u8x0 (d13685 v h) b10 b4 b572 (neg2 b92) b571 b411 b60
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b539 : ¬ v 539 := u4x0 (d11399 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b81 : v 81 := u15x5 (d14111 v h) (neg2 b2) (neg2 b7) (neg2 b35) (neg2 b24) b373 b3 b19 (neg2 b378) (neg2 b18) b20 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b63 : v 63 := u7x2 (d13506 v h) b347 b33 b34 (neg2 b17) (neg2 b18) (neg2 b376)
  have b508 : ¬ v 508 := u2x0 h.g29.c2552 (neg2 b81)
  have b379 : v 379 := u2x0 h.g29.c2532 (neg2 b81)
  have b540 : ¬ v 540 := u3x0 h.g31.c2683 (neg2 b63) b9
  have b542 : v 542 := u10x0 (d11597 v h) b508 (neg2 b379) b33 b373 b540 b9 b1 (neg2 b84) b539
  exact u7x7 (d11599 v h) (neg2 b542) b508 (neg2 b379) b373 b9 b1 b507

theorem d14123 (v : Nat → Prop) (h : Inputs v) : ¬ v 509 ∨ v 2 ∨ v 10 ∨ v 59 ∨ v 3 ∨ v 33 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b413 : ¬ v 413 := u3x0 h.g24.c2186 (neg2 b299) b10
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b323 : ¬ v 323 := u4x3 (d10605 v h) b3 b413 b60
  have b386 : v 386 := u5x3 (d9714 v h) b59 (neg2 b376) b385 b2
  exact u2x2 h.g23.c2079 (neg2 b386) b323

theorem d14124 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 19 ∨ ¬ v 378 ∨ ¬ v 18 ∨ v 20 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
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
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b476 : v 476 := u5x0 (d14093 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b5 : ¬ v 5 := u4x0 (d13879 v h) (neg2 b6) (neg2 b17) (neg2 b69)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b572 : ¬ v 572 := u3x0 h.g34.c3020 (neg2 b62) b8
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b571 : ¬ v 571 := u3x0 h.g34.c3011 (neg2 b378) b8
  have b3 : ¬ v 3 := u10x0 (d14098 v h) b8 b19 (neg2 b378) (neg2 b18) b20 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b285 : ¬ v 285 := u3x0 (d12426 v h) (neg2 b138) (neg2 b173)
  have b333 : ¬ v 333 := u3x0 (d11516 v h) (neg2 b6) (neg2 b138)
  have b218 : ¬ v 218 := u2x0 h.g12.c1079 (neg2 b92)
  have b21 : v 21 := u10x0 (d14118 v h) b8 b19 (neg2 b378) (neg2 b18) b20 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b219 : v 219 := u6x3 (d9860 v h) b80 (neg2 b72) b218 b8 b217
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b4 : ¬ v 4 := u4x0 h.g2.c181 (neg2 b16) (neg2 b18) (neg2 b24)
  have b10 : ¬ v 10 := u4x0 h.g2.c193 (neg2 b16) (neg2 b21) (neg2 b24)
  have b347 : ¬ v 347 := u8x0 (d13685 v h) b10 b4 b572 (neg2 b92) b571 b411 b60
  have b35 : v 35 := u14x0 (d14120 v h) (neg2 b21) b333 b3 b411 b19 (neg2 b378) (neg2 b18) b20 (neg2 b476) b33 b5 (neg2 b17) (neg2 b69)
  have b7 : v 7 := u12x0 (d14121 v h) (neg2 b35) (neg2 b21) b3 b411 (neg2 b18) b20 (neg2 b476) b507 b118 (neg2 b17) (neg2 b69)
  have b2 : ¬ v 2 := u10x0 (d14122 v h) b8 b19 (neg2 b378) (neg2 b18) b20 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b509 : ¬ v 509 := u7x0 (d14123 v h) b2 b10 b59 b3 b33 b60
  have b508 : v 508 := u4x2 (d10119 v h) b347 b509 b507
  have b27 : v 27 := u15x0 (d14114 v h) b2 (neg2 b7) (neg2 b35) (neg2 b508) b3 b19 (neg2 b378) b539 b20 (neg2 b476) b33 b5 (neg2 b6) (neg2 b69)
  have b64 : ¬ v 64 := u5x0 (d14115 v h) (neg2 b27) (neg2 b35) (neg2 b508) (neg2 b476)
  have b540 : ¬ v 540 := u2x0 h.g31.c2677 b64
  have b11 : v 11 := u7x0 (d13696 v h) b3 b2 b540 b373 b539 (neg2 b69)
  have b38 : ¬ v 38 := u4x3 h.g1.c104 (neg2 b7) (neg2 b11) (neg2 b36)
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  have b58 : v 58 := u6x0 (d9796 v h) (neg2 b75) b124 b33 b123 b122
  have b283 : ¬ v 283 := u3x0 h.g15.c1351 (neg2 b58) b2
  have b331 : ¬ v 331 := u3x0 h.g19.c1723 (neg2 b58) b2
  exact u10x10 (d14117 v h) b26 b331 b283 b2 b333 b285 b411 (neg2 b101) (neg2 b62) (neg2 b69)

theorem d14126 (v : Nat → Prop) (h : Inputs v) : ¬ v 411 ∨ v 35 ∨ v 339 ∨ v 291 ∨ v 443 ∨ ¬ v 102 ∨ v 444 ∨ ¬ v 62 ∨ v 5 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b411 : v 411 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b82 : ¬ v 82 := u2x1 h.g24.c2164 (neg2 b411)
  have b83 : ¬ v 83 := u2x1 h.g24.c2165 (neg2 b411)
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  exact u12x12 (d14086 v h) b35 (neg2 b102) b444 b443 b339 b291 b337 b289 b336 b288 b5 (neg2 b84)

theorem d14127 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 2 ∨ ¬ v 24 ∨ v 81 ∨ v 253 ∨ ¬ v 18 ∨ v 20 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b476 : v 476 := u5x0 (d14093 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b138 : ¬ v 138 := u9x3 (d14105 v h) (neg2 b2) b7 (neg2 b24) (neg2 b18) b20 (neg2 b476) (neg2 b17) (neg2 b69)
  have b213 : v 213 := u6x3 (d9856 v h) b80 (neg2 b57) b7 b212 b214
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b94 : v 94 := u2x1 h.g12.c1064 (neg2 b213)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b10 : ¬ v 10 := u4x1 h.g2.c211 (neg2 b6) (neg2 b27) (neg2 b29)
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  exact u2x2 h.g14.c1221 (neg2 b254) b16

theorem d14128 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 24 ∨ v 373 ∨ v 81 ∨ ¬ v 13 ∨ ¬ v 8 ∨ ¬ v 18 ∨ v 20 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b476 : v 476 := u5x0 (d14093 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b5 : ¬ v 5 := u4x0 (d13879 v h) (neg2 b6) (neg2 b17) (neg2 b69)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b9 : v 9 := u6x4 (d9880 v h) b81 (neg2 b57) b248 b249 b247
  have b7 : v 7 := u11x0 (d14127 v h) (neg2 b2) (neg2 b24) b81 b253 (neg2 b18) b20 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b39 : ¬ v 39 := u4x3 h.g1.c105 (neg2 b7) (neg2 b13) (neg2 b36)
  have b10 : ¬ v 10 := u4x3 h.g0.c19 (neg2 b7) (neg2 b9) (neg2 b8)
  have b158 : ¬ v 158 := u2x0 h.g9.c832 b39
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b3 : ¬ v 3 := u4x0 h.g2.c175 (neg2 b16) (neg2 b17) (neg2 b24)
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b157 : ¬ v 157 := u2x0 h.g9.c827 b85
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b327 : ¬ v 327 := u3x0 h.g19.c1693 (neg2 b92) b3
  have b279 : ¬ v 279 := u3x0 h.g15.c1321 (neg2 b92) b3
  exact u19x19 (d14110 v h) b158 (neg2 b2) (neg2 b7) b373 b279 b327 b157 b3 (neg2 b18) b328 b280 b159 b124 (neg2 b36) (neg2 b62) b33 b123 (neg2 b17) (neg2 b84)

theorem d14129 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 2 ∨ ¬ v 24 ∨ ¬ v 508 ∨ v 411 ∨ v 79 ∨ v 35 ∨ ¬ v 18 ∨ v 20 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b138 : v 138 := u4x1 (d11432 v h) b2 (neg2 b84) b136
  have b333 : ¬ v 333 := u3x0 (d11516 v h) (neg2 b6) (neg2 b138)
  have b59 : ¬ v 59 := u3x1 h.g29.c2553 (neg2 b508) b33
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b476 : v 476 := u5x0 (d14093 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b5 : ¬ v 5 := u4x0 (d13879 v h) (neg2 b6) (neg2 b17) (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b178 : v 178 := u6x5 (d9832 v h) b79 (neg2 b57) b179 b177 b5
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b539 : ¬ v 539 := u4x0 (d11399 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b3 : v 3 := u14x5 (d14100 v h) b7 b35 (neg2 b24) (neg2 b508) b333 b411 (neg2 b18) b20 (neg2 b476) b33 b118 (neg2 b17) (neg2 b69)
  have b1 : v 1 := u7x0 (d14106 v h) b2 b540 b59 b411 b539 (neg2 b69)
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b27 : v 27 := u11x0 (d13939 v h) (neg2 b13) b79 (neg2 b57) b80 (neg2 b1) b20 b7 b189 (neg2 b17) (neg2 b69)
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b10 : ¬ v 10 := u4x1 h.g2.c211 (neg2 b6) (neg2 b27) (neg2 b29)
  exact u6x6 (d9884 v h) b81 (neg2 b72) b254 b10 b252 b253

theorem d14130 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 7 ∨ v 2 ∨ ¬ v 24 ∨ v 59 ∨ v 81 ∨ ¬ v 63 ∨ v 411 ∨ v 253 ∨ ¬ v 8 ∨ v 539 ∨ ¬ v 72 ∨ v 252 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b1 : ¬ v 1 := u4x0 h.g0.c3 (neg2 b7) (neg2 b3) (neg2 b8)
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b540 : v 540 := u7x2 (d14106 v h) b1 b2 b59 b411 b539 (neg2 b69)
  have b10 : v 10 := u6x3 (d9884 v h) b81 (neg2 b72) b254 b252 b253
  have b9 : v 9 := u3x2 h.g31.c2683 (neg2 b540) (neg2 b63)
  exact u4x4 h.g0.c19 (neg2 b7) (neg2 b9) (neg2 b8) (neg2 b10)

theorem d14131 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 19 ∨ ¬ v 378 ∨ ¬ v 18 ∨ v 20 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b5 : ¬ v 5 := u4x0 (d13879 v h) (neg2 b6) (neg2 b17) (neg2 b69)
  have b476 : v 476 := u5x0 (d14093 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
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
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b8 : v 8 := u9x0 (d14124 v h) b19 (neg2 b378) (neg2 b18) b20 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b411 : ¬ v 411 := u10x0 (d14126 v h) b35 b339 b291 b443 (neg2 b102) b444 (neg2 b62) b5 (neg2 b84)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b79 : ¬ v 79 := u11x0 (d14102 v h) b35 b339 b291 b19 b443 (neg2 b102) b444 (neg2 b62) b5 (neg2 b84)
  have b178 : v 178 := u6x5 (d9832 v h) b79 (neg2 b57) b179 b177 b5
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b547 : ¬ v 547 := u3x0 h.g31.c2755 (neg2 b378) b20
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b539 : ¬ v 539 := u4x0 (d11399 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b194 : ¬ v 194 := u2x0 h.g11.c971 b100
  have b548 : ¬ v 548 := u3x0 h.g32.c2764 (neg2 b62) b20
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b508 : v 508 := u9x2 (d13753 v h) b575 b21 b576 b19 b443 b444 b507 (neg2 b93)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b612 : ¬ v 612 := u3x0 (d13544 v h) (neg2 b508) (neg2 b476)
  have b59 : ¬ v 59 := u3x1 h.g29.c2553 (neg2 b508) b33
  have b259 : v 259 := u6x2 (d9888 v h) b81 (neg2 b73) b21 b257 b258
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b2 : ¬ v 2 := u12x0 (d14128 v h) (neg2 b24) b373 b81 (neg2 b13) (neg2 b8) (neg2 b18) b20 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b138 : v 138 := u4x1 (d11432 v h) b2 (neg2 b84) b136
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b7 : v 7 := u13x0 (d14129 v h) b2 (neg2 b24) (neg2 b508) b411 b79 b35 (neg2 b18) b20 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b14 : ¬ v 14 := u4x3 h.g0.c21 (neg2 b7) (neg2 b13) (neg2 b8)
  have b39 : ¬ v 39 := u4x3 h.g1.c105 (neg2 b7) (neg2 b13) (neg2 b36)
  have b193 : ¬ v 193 := u2x0 h.g11.c970 b39
  have b65 : ¬ v 65 := u3x1 h.g29.c2558 (neg2 b508) b39
  have b192 : v 192 := u6x5 (d9844 v h) b79 (neg2 b75) b193 b194 b35
  have b572 : ¬ v 572 := u2x0 h.g34.c3015 b65
  have b86 : v 86 := u2x1 h.g11.c965 (neg2 b192)
  have b38 : v 38 := u2x1 h.g11.c967 (neg2 b192)
  have b12 : ¬ v 12 := u4x1 h.g3.c244 (neg2 b8) (neg2 b36) (neg2 b38)
  have b3 : ¬ v 3 := u15x0 (d14130 v h) (neg2 b7) b2 (neg2 b24) b59 b81 (neg2 b63) b411 b253 (neg2 b8) b539 (neg2 b72) b252 (neg2 b17) (neg2 b69)
  have b571 : ¬ v 571 := u2x0 (d8450 v h) b3
  have b413 : v 413 := u14x0 (d13710 v h) b2 b3 b575 b19 b35 (neg2 b7) b444 b576 b612 (neg2 b476) b539 b208 (neg2 b69)
  have b311 : ¬ v 311 := u3x1 h.g24.c2188 (neg2 b413) b14
  have b305 : ¬ v 305 := u3x1 h.g24.c2187 (neg2 b413) b12
  have b574 : v 574 := u5x1 (d10191 v h) b311 b572 b571 (neg2 b92)
  have b550 : v 550 := u5x4 (d10143 v h) b305 (neg2 b86) b548 b547
  have b353 : ¬ v 353 := u3x1 h.g34.c3038 (neg2 b574) b12
  exact u2x2 h.g32.c2776 (neg2 b550) b353

theorem d14132 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ v 35 ∨ v 339 ∨ v 291 ∨ v 443 ∨ ¬ v 102 ∨ v 444 ∨ ¬ v 62 ∨ v 5 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b337 : ¬ v 337 := u3x0 h.g20.c1772 (neg2 b81) b35
  have b289 : ¬ v 289 := u3x0 h.g16.c1400 (neg2 b81) b35
  exact u12x12 (d14086 v h) b35 (neg2 b102) b444 b443 b339 b291 b337 b289 b336 b288 b5 (neg2 b84)

theorem d14133 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 378 ∨ ¬ v 18 ∨ v 20 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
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
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b476 : v 476 := u5x0 (d14093 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b5 : ¬ v 5 := u4x0 (d13879 v h) (neg2 b6) (neg2 b17) (neg2 b69)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b8 : v 8 := u9x0 (d14124 v h) b19 (neg2 b378) (neg2 b18) b20 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b79 : ¬ v 79 := u11x0 (d14102 v h) b35 b339 b291 b19 b443 (neg2 b102) b444 (neg2 b62) b5 (neg2 b84)
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b178 : v 178 := u6x5 (d9832 v h) b79 (neg2 b57) b179 b177 b5
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b411 : ¬ v 411 := u10x0 (d14126 v h) b35 b339 b291 b443 (neg2 b102) b444 (neg2 b62) b5 (neg2 b84)
  have b21 : v 21 := u9x0 (d14131 v h) b19 (neg2 b378) (neg2 b18) b20 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b81 : ¬ v 81 := u10x0 (d14132 v h) b35 b339 b291 b443 (neg2 b102) b444 (neg2 b62) b5 (neg2 b84)
  have b2 : ¬ v 2 := u12x0 (d14128 v h) (neg2 b24) b373 b81 (neg2 b13) (neg2 b8) (neg2 b18) b20 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b138 : v 138 := u4x1 (d11432 v h) b2 (neg2 b84) b136
  have b333 : ¬ v 333 := u3x0 (d11516 v h) (neg2 b6) (neg2 b138)
  have b3 : v 3 := u14x3 (d14120 v h) b35 (neg2 b21) b333 b411 b19 (neg2 b378) (neg2 b18) b20 (neg2 b476) b33 b5 (neg2 b17) (neg2 b69)
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  exact u6x6 (d9884 v h) b81 (neg2 b72) b254 b10 b252 b253

theorem d14134 (v : Nat → Prop) (h : Inputs v) : v 24 ∨ v 291 ∨ v 339 ∨ ¬ v 19 ∨ v 443 ∨ v 444 ∨ v 20 ∨ v 336 ∨ v 288 ∨ ¬ v 75 ∨ ¬ v 73 ∨ v 80 ∨ v 33 ∨ v 123 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : ¬ v 24 := fun z => rejected (Or.inl z)
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inl z))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b336 : ¬ v 336 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b288 : ¬ v 288 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b222 : v 222 := u6x5 (d9864 v h) b80 (neg2 b73) b224 b223 b20
  have b87 : v 87 := u2x1 h.g12.c1089 (neg2 b222)
  have b22 : v 22 := u2x1 h.g12.c1091 (neg2 b222)
  have b25 : v 25 := u3x2 h.g7.c625 (neg2 b69) (neg2 b87)
  have b21 : ¬ v 21 := u4x1 h.g3.c312 (neg2 b17) (neg2 b25) (neg2 b29)
  have b27 : ¬ v 27 := u4x3 h.g3.c310 (neg2 b17) (neg2 b19) (neg2 b25)
  have b81 : v 81 := u6x0 (d9888 v h) (neg2 b73) b259 b21 b257 b258
  have b35 : v 35 := u17x13 (d14063 v h) (neg2 b73) b259 b224 b80 b27 b336 b288 b444 b291 b339 b21 b443 b20 (neg2 b101) b257 (neg2 b93)
  have b122 : v 122 := u6x5 (d9797 v h) (neg2 b81) (neg2 b75) b124 b33 b123
  have b38 : ¬ v 38 := u4x3 h.g4.c352 (neg2 b19) (neg2 b22) (neg2 b35)
  exact u2x2 h.g8.c691 (neg2 b122) b38

theorem d14135 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 248 ∨ v 249 ∨ ¬ v 7 ∨ ¬ v 2 ∨ v 22 ∨ ¬ v 12 ∨ v 254 ∨ v 253 ∨ v 291 ∨ v 339 ∨ v 157 ∨ v 443 ∨ v 575 ∨ v 539 ∨ ¬ v 18 ∨ v 20 ∨ ¬ v 476 ∨ v 252 ∨ v 5 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b248 : ¬ v 248 := fun z => rejected (Or.inr (Or.inl z))
  have b249 : ¬ v 249 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b254 : ¬ v 254 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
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
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b354 : ¬ v 354 := u2x0 h.g21.c1890 (neg2 b62)
  have b306 : ¬ v 306 := u2x0 h.g17.c1518 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b81 : ¬ v 81 := u10x0 (d14132 v h) b35 b339 b291 b443 (neg2 b102) b444 (neg2 b62) b5 (neg2 b84)
  have b10 : v 10 := u6x3 (d9884 v h) b81 (neg2 b72) b254 b252 b253
  have b9 : v 9 := u6x4 (d9880 v h) b81 (neg2 b57) b248 b249 b247
  have b30 : ¬ v 30 := u4x3 h.g2.c219 (neg2 b10) (neg2 b12) (neg2 b29)
  have b79 : v 79 := u13x0 (d14101 v h) (neg2 b10) (neg2 b9) (neg2 b2) (neg2 b7) b35 b157 b575 (neg2 b18) b20 (neg2 b62) b5 (neg2 b69)
  have b64 : ¬ v 64 := u3x1 h.g28.c2431 (neg2 b476) b30
  have b358 : ¬ v 358 := u3x0 h.g21.c1928 (neg2 b101) b30
  have b310 : ¬ v 310 := u3x0 h.g17.c1556 (neg2 b101) b30
  have b355 : ¬ v 355 := u3x0 h.g21.c1905 (neg2 b79) b22
  have b307 : ¬ v 307 := u3x0 h.g17.c1533 (neg2 b79) b22
  have b540 : ¬ v 540 := u2x0 h.g31.c2677 b64
  have b353 : ¬ v 353 := u6x4 (d10100 v h) b22 (neg2 b93) b354 b355 b358
  have b305 : ¬ v 305 := u6x3 (d10044 v h) b22 (neg2 b93) b310 b307 b306
  have b542 : ¬ v 542 := u2x0 h.g31.c2694 b353
  exact u5x5 (d10127 v h) b305 b542 b540 b539 (neg2 b84)

theorem d14136 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ v 27 ∨ ¬ v 87 ∨ v 291 ∨ v 339 ∨ v 443 ∨ ¬ v 101 ∨ v 444 ∨ ¬ v 62 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  exact u11x11 (d6381 v h) (neg2 b87) (neg2 b101) b444 b339 b291 b289 b337 b443 b336 b288 b27

theorem d14137 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 35 ∨ v 22 ∨ ¬ v 12 ∨ v 254 ∨ ¬ v 24 ∨ ¬ v 138 ∨ v 157 ∨ v 443 ∨ v 575 ∨ ¬ v 18 ∨ v 20 ∨ ¬ v 476 ∨ v 252 ∨ v 5 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b254 : ¬ v 254 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  have b339 : ¬ v 339 := u4x0 (d11567 v h) (neg2 b138) (neg2 b173) (neg2 b18)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b539 : ¬ v 539 := u4x0 (d11399 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b7 : v 7 := u9x1 (d14105 v h) (neg2 b2) (neg2 b24) (neg2 b138) (neg2 b18) b20 (neg2 b476) (neg2 b17) (neg2 b69)
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  exact u21x21 (d14135 v h) b35 b248 b249 (neg2 b7) (neg2 b2) b22 (neg2 b12) b254 b253 b291 b339 b157 b443 b575 b539 (neg2 b18) b20 (neg2 b476) b252 b5 (neg2 b69)

theorem d14138 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 2 ∨ v 540 ∨ v 35 ∨ ¬ v 38 ∨ v 612 ∨ ¬ v 377 ∨ ¬ v 24 ∨ v 213 ∨ v 333 ∨ v 3 ∨ v 443 ∨ ¬ v 18 ∨ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 118 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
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
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b508 : ¬ v 508 := u14x3 (d14100 v h) b7 b35 (neg2 b24) b333 b3 b411 (neg2 b18) b20 (neg2 b476) b33 b118 (neg2 b17) (neg2 b69)
  have b214 : v 214 := u6x5 (d9856 v h) b80 (neg2 b57) b7 b213 b212
  have b11 : v 11 := u7x0 (d13696 v h) b3 b2 b540 b373 b539 (neg2 b69)
  have b40 : v 40 := u8x2 (d4989 v h) (neg2 b102) b35 b612 b508 b443 (neg2 b377) b444
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  exact u4x4 h.g1.c111 (neg2 b11) (neg2 b15) (neg2 b38) (neg2 b40)

theorem d14139 (v : Nat → Prop) (h : Inputs v) : ¬ v 217 ∨ ¬ v 378 ∨ ¬ v 18 ∨ v 20 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b217 : v 217 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b19 : v 19 := u8x0 (d14133 v h) (neg2 b378) (neg2 b18) b20 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b5 : ¬ v 5 := u4x0 (d13879 v h) (neg2 b6) (neg2 b17) (neg2 b69)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b476 : v 476 := u5x0 (d14093 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b3 : ¬ v 3 := u4x0 h.g2.c170 (neg2 b6) (neg2 b17) (neg2 b19)
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b339 : ¬ v 339 := u4x0 (d11567 v h) (neg2 b138) (neg2 b173) (neg2 b18)
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  have b24 : v 24 := u16x0 (d14134 v h) b291 b339 (neg2 b19) b443 b444 b20 b336 b288 (neg2 b75) (neg2 b73) b80 b33 b123 (neg2 b17) (neg2 b69)
  have b16 : ¬ v 16 := u4x1 h.g2.c186 (neg2 b6) (neg2 b19) (neg2 b24)
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b94 : ¬ v 94 := u5x0 (d13677 v h) (neg2 b19) (neg2 b138) (neg2 b18) (neg2 b173)
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b333 : ¬ v 333 := u3x0 (d11516 v h) (neg2 b6) (neg2 b138)
  have b157 : ¬ v 157 := u2x0 h.g9.c827 b85
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b539 : ¬ v 539 := u4x0 (d11399 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b87 : v 87 := u2x1 h.g12.c1075 (neg2 b217)
  have b12 : v 12 := u2x1 h.g12.c1077 (neg2 b217)
  have b25 : v 25 := u3x2 h.g7.c625 (neg2 b69) (neg2 b87)
  have b22 : ¬ v 22 := u4x3 h.g2.c184 (neg2 b6) (neg2 b12) (neg2 b19)
  have b21 : ¬ v 21 := u4x1 h.g3.c312 (neg2 b17) (neg2 b25) (neg2 b29)
  have b27 : ¬ v 27 := u4x3 h.g3.c310 (neg2 b17) (neg2 b19) (neg2 b25)
  have b32 : ¬ v 32 := u4x3 h.g3.c315 (neg2 b17) (neg2 b24) (neg2 b25)
  have b347 : ¬ v 347 := u9x0 (d13675 v h) b575 (neg2 b19) b21 b576 (neg2 b138) b411 (neg2 b6) (neg2 b69)
  have b61 : ¬ v 61 := u3x1 h.g27.c2429 (neg2 b476) b27
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b58 : ¬ v 58 := u10x0 (d14136 v h) b27 (neg2 b87) b291 b339 b443 (neg2 b101) b444 (neg2 b62) b5
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b35 : ¬ v 35 := u4x2 h.g2.c240 (neg2 b6) (neg2 b12) (neg2 b38)
  have b81 : ¬ v 81 := u10x0 (d14132 v h) b35 b339 b291 b443 (neg2 b102) b444 (neg2 b62) b5 (neg2 b84)
  have b10 : v 10 := u6x3 (d9884 v h) b81 (neg2 b72) b254 b252 b253
  have b30 : ¬ v 30 := u4x3 h.g2.c219 (neg2 b10) (neg2 b12) (neg2 b29)
  have b37 : ¬ v 37 := u4x2 h.g3.c247 (neg2 b10) (neg2 b12) (neg2 b38)
  have b64 : ¬ v 64 := u3x1 h.g28.c2431 (neg2 b476) b30
  have b540 : ¬ v 540 := u2x0 h.g31.c2677 b64
  have b2 : ¬ v 2 := u17x0 (d14137 v h) b35 b22 (neg2 b12) b254 (neg2 b24) (neg2 b138) b157 b443 b575 (neg2 b18) b20 (neg2 b476) b252 b5 (neg2 b17) (neg2 b69)
  have b7 : v 7 := u19x0 (d14138 v h) b2 b540 b35 (neg2 b38) b612 (neg2 b377) (neg2 b24) b213 b333 b3 b443 (neg2 b18) b20 (neg2 b476) b33 b118 (neg2 b17) (neg2 b69)
  have b11 : ¬ v 11 := u4x1 h.g1.c104 (neg2 b7) (neg2 b36) (neg2 b38)
  have b373 : v 373 := u7x4 (d13696 v h) b11 b3 b2 b540 b539 (neg2 b69)
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b508 : ¬ v 508 := u3x0 h.g29.c2553 (neg2 b59) b33
  have b40 : v 40 := u8x2 (d4989 v h) (neg2 b102) b35 b612 b508 b443 (neg2 b377) b444
  have b34 : v 34 := u9x4 (d13822 v h) b508 b612 b347 b37 (neg2 b102) b411 b507 b60
  exact u4x4 h.g4.c349 (neg2 b18) (neg2 b24) (neg2 b34) (neg2 b40)

theorem d14140 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 10 ∨ v 248 ∨ v 81 ∨ ¬ v 8 ∨ ¬ v 24 ∨ ¬ v 138 ∨ ¬ v 18 ∨ v 20 ∨ ¬ v 476 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b248 : ¬ v 248 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b7 : v 7 := u9x1 (d14105 v h) (neg2 b2) (neg2 b24) (neg2 b138) (neg2 b18) b20 (neg2 b476) (neg2 b17) (neg2 b69)
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b9 : ¬ v 9 := u4x1 h.g0.c19 (neg2 b7) (neg2 b8) (neg2 b10)
  exact u6x6 (d9880 v h) b81 (neg2 b57) b248 b249 b9 b247

theorem d14141 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 347 ∨ v 21 ∨ v 35 ∨ ¬ v 24 ∨ v 333 ∨ v 3 ∨ ¬ v 378 ∨ ¬ v 18 ∨ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 5 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b347 : ¬ v 347 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b508 : ¬ v 508 := u14x3 (d14100 v h) b7 b35 (neg2 b24) b333 b3 b411 (neg2 b18) b20 (neg2 b476) b33 b118 (neg2 b17) (neg2 b69)
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b445 : ¬ v 445 := u3x0 h.g26.c2312 (neg2 b299) b21
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b375 : v 375 := u5x3 (d10305 v h) b7 (neg2 b378) b374 b373
  exact u3x3 h.g23.c2066 (neg2 b375) (neg2 b335) b5

theorem d14142 (v : Nat → Prop) (h : Inputs v) : v 508 ∨ v 1 ∨ v 40 ∨ v 9 ∨ v 37 ∨ v 21 ∨ ¬ v 377 ∨ v 35 ∨ ¬ v 8 ∨ v 3 ∨ v 443 ∨ ¬ v 18 ∨ v 444 ∨ v 20 ∨ v 80 ∨ v 33 ∨ v 91 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : ¬ v 508 := fun z => rejected (Or.inl z)
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b34 : ¬ v 34 := u15x3 (d14074 v h) b9 b1 b80 b3 b20 b35 b508 b243 (neg2 b36) (neg2 b18) (neg2 b8) b33 b91 (neg2 b69)
  have b612 : v 612 := u8x3 (d4989 v h) (neg2 b102) b35 b40 b508 b443 (neg2 b377) b444
  have b63 : v 63 := u9x0 (d13744 v h) b21 b33 b34 b443 b444 (neg2 b18) (neg2 b17) (neg2 b376)
  exact u3x3 h.g39.c3441 (neg2 b612) (neg2 b63) b37

theorem d14143 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ ¬ v 18 ∨ v 20 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b476 : v 476 := u5x0 (d14093 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b5 : ¬ v 5 := u4x0 (d13879 v h) (neg2 b6) (neg2 b17) (neg2 b69)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b19 : v 19 := u8x0 (d14133 v h) (neg2 b378) (neg2 b18) b20 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b3 : ¬ v 3 := u4x0 h.g2.c170 (neg2 b6) (neg2 b17) (neg2 b19)
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b339 : ¬ v 339 := u4x0 (d11567 v h) (neg2 b138) (neg2 b173) (neg2 b18)
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  have b333 : ¬ v 333 := u3x0 (d11516 v h) (neg2 b6) (neg2 b138)
  have b218 : ¬ v 218 := u2x0 h.g12.c1079 (neg2 b92)
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b24 : v 24 := u16x0 (d14134 v h) b291 b339 (neg2 b19) b443 b444 b20 b336 b288 (neg2 b75) (neg2 b73) b80 b33 b123 (neg2 b17) (neg2 b69)
  have b16 : ¬ v 16 := u4x1 h.g2.c186 (neg2 b6) (neg2 b19) (neg2 b24)
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b217 : ¬ v 217 := u8x0 (d14139 v h) (neg2 b378) (neg2 b18) b20 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b8 : v 8 := u6x4 (d9860 v h) b80 (neg2 b72) b218 b219 b217
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b81 : ¬ v 81 := u10x0 (d14132 v h) b35 b339 b291 b443 (neg2 b102) b444 (neg2 b62) b5 (neg2 b84)
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b61 : ¬ v 61 := u11x0 (d14075 v h) b336 b288 b444 b291 b339 b443 b340 b292 b5 (neg2 b84)
  have b10 : v 10 := u6x3 (d9884 v h) b81 (neg2 b72) b254 b252 b253
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b21 : ¬ v 21 := u4x3 h.g2.c183 (neg2 b6) (neg2 b10) (neg2 b19)
  have b37 : ¬ v 37 := u4x3 h.g2.c243 (neg2 b8) (neg2 b10) (neg2 b36)
  have b347 : ¬ v 347 := u9x0 (d13675 v h) b575 (neg2 b19) b21 b576 (neg2 b138) b411 (neg2 b6) (neg2 b69)
  have b7 : v 7 := u15x0 (d14141 v h) b347 b21 b35 (neg2 b24) b333 b3 (neg2 b378) (neg2 b18) b20 (neg2 b476) b33 b5 (neg2 b17) (neg2 b69)
  have b9 : ¬ v 9 := u4x1 h.g0.c19 (neg2 b7) (neg2 b8) (neg2 b10)
  have b249 : v 249 := u6x3 (d9880 v h) b81 (neg2 b57) b248 b9 b247
  have b15 : v 15 := u2x1 h.g13.c1207 (neg2 b249)
  have b40 : ¬ v 40 := u4x3 h.g1.c106 (neg2 b7) (neg2 b15) (neg2 b36)
  have b1 : ¬ v 1 := u4x0 h.g0.c35 (neg2 b15) (neg2 b17) (neg2 b24)
  have b508 : v 508 := u19x0 (d14142 v h) b1 b40 b9 b37 b21 (neg2 b377) b35 (neg2 b8) b3 b443 (neg2 b18) b444 b20 b80 b33 b91 (neg2 b17) (neg2 b69)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b612 : ¬ v 612 := u3x0 (d13544 v h) (neg2 b508) (neg2 b476)
  have b540 : v 540 := u14x1 (d14099 v h) (neg2 b15) b35 (neg2 b24) b612 (neg2 b508) b3 b411 (neg2 b18) (neg2 b102) b444 b33 (neg2 b17) (neg2 b69)
  exact u3x3 h.g31.c2683 (neg2 b540) (neg2 b63) b9

theorem d14144 (v : Nat → Prop) (h : Inputs v) : v 24 ∨ v 81 ∨ v 20 ∨ ¬ v 73 ∨ v 80 ∨ v 257 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : ¬ v 24 := fun z => rejected (Or.inl z)
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b257 : ¬ v 257 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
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
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b222 : v 222 := u6x5 (d9864 v h) b80 (neg2 b73) b224 b223 b20
  have b21 : v 21 := u6x3 (d9888 v h) b81 (neg2 b73) b259 b257 b258
  have b87 : v 87 := u2x1 h.g12.c1089 (neg2 b222)
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  exact u3x3 h.g7.c625 (neg2 b69) (neg2 b87) b25

theorem d14145 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 253 ∨ v 8 ∨ ¬ v 24 ∨ v 81 ∨ ¬ v 29 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b476 : v 476 := u5x0 (d14093 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b21 : v 21 := u10x2 (d14094 v h) b253 b81 (neg2 b3) b8 (neg2 b29) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  exact u6x6 (d9884 v h) b81 (neg2 b72) b254 b10 b252 b253

theorem d14146 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 8 ∨ v 19 ∨ v 378 ∨ v 20 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b476 : v 476 := u5x0 (d14093 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b81 : ¬ v 81 := u2x1 h.g27.c2406 b378
  have b24 : v 24 := u8x0 (d14144 v h) b81 b20 (neg2 b73) b80 b257 (neg2 b17) (neg2 b69)
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b5 : ¬ v 5 := u4x0 (d13879 v h) (neg2 b6) (neg2 b17) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b443 : v 443 := u12x3 (d14086 v h) b35 (neg2 b102) b444 b339 b291 b337 b289 b336 b288 b5 (neg2 b84)
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b3 : ¬ v 3 := u10x0 (d14145 v h) b253 b8 (neg2 b24) b81 (neg2 b29) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b138 : ¬ v 138 := u3x2 (d10454 v h) b411 (neg2 b443)
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  exact u3x3 (d10443 v h) (neg2 b69) b137 b138

theorem d14147 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 217 ∨ v 8 ∨ ¬ v 24 ∨ v 81 ∨ v 58 ∨ v 208 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b5 : ¬ v 5 := u4x0 (d13879 v h) (neg2 b6) (neg2 b17) (neg2 b69)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b476 : v 476 := u5x0 (d14093 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b253 : v 253 := u10x1 (d14145 v h) (neg2 b3) b8 (neg2 b24) b81 (neg2 b29) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b95 : v 95 := u2x1 h.g14.c1216 (neg2 b253)
  have b218 : v 218 := u6x2 (d9860 v h) b80 (neg2 b72) b219 b8 b217
  have b94 : v 94 := u2x1 h.g12.c1078 (neg2 b218)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b30 : ¬ v 30 := u5x1 (d9406 v h) (neg2 b173) (neg2 b38) (neg2 b95) (neg2 b94)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b117 : ¬ v 117 := u2x0 h.g7.c677 b30
  exact u6x6 (d9793 v h) b58 (neg2 b74) b119 b117 b25 b118

theorem d14148 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 19 ∨ v 378 ∨ v 20 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b476 : v 476 := u5x0 (d14093 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b81 : ¬ v 81 := u2x1 h.g27.c2406 b378
  have b24 : v 24 := u8x0 (d14144 v h) b81 b20 (neg2 b73) b80 b257 (neg2 b17) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b5 : ¬ v 5 := u4x0 (d13879 v h) (neg2 b6) (neg2 b17) (neg2 b69)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b108 : ¬ v 108 := u2x0 h.g7.c650 b91
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b35 : v 35 := u9x0 (d14146 v h) b8 b19 b378 b20 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b12 : ¬ v 12 := u4x1 h.g2.c240 (neg2 b6) (neg2 b35) (neg2 b38)
  have b107 : ¬ v 107 := u2x0 h.g7.c649 b12
  have b217 : ¬ v 217 := u2x0 h.g12.c1077 b12
  have b3 : ¬ v 3 := u11x0 (d14147 v h) b217 b8 (neg2 b24) b81 b58 b208 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b109 : v 109 := u6x2 (d9784 v h) b58 (neg2 b72) b108 b3 b107
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b98 : v 98 := u2x1 h.g7.c653 (neg2 b109)
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b292 : ¬ v 292 := u3x0 h.g16.c1417 (neg2 b98) b5
  have b340 : ¬ v 340 := u3x0 h.g20.c1789 (neg2 b98) b5
  have b287 : ¬ v 287 := u7x6 (d10023 v h) b5 (neg2 b84) b292 b291 b289 b288
  have b335 : ¬ v 335 := u7x4 (d10079 v h) b5 (neg2 b84) b340 b337 b339 b336
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b443 : v 443 := u4x2 (d10342 v h) b335 b445 b444
  exact u3x3 (d10454 v h) b411 (neg2 b443) (neg2 b138)

theorem d14149 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 19 ∨ ¬ v 18 ∨ v 20 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b378 : ¬ v 378 := u7x0 (d14143 v h) (neg2 b18) b20 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b8 : v 8 := u8x0 (d14148 v h) b19 b378 b20 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b5 : ¬ v 5 := u4x0 (d13879 v h) (neg2 b6) (neg2 b17) (neg2 b69)
  have b476 : v 476 := u5x0 (d14093 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b443 : v 443 := u12x3 (d14086 v h) b35 (neg2 b102) b444 b339 b291 b337 b289 b336 b288 b5 (neg2 b84)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b81 : ¬ v 81 := u2x1 h.g27.c2406 b378
  have b24 : v 24 := u8x0 (d14144 v h) b81 b20 (neg2 b73) b80 b257 (neg2 b17) (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b79 : ¬ v 79 := u2x1 h.g27.c2404 b378
  have b178 : v 178 := u6x5 (d9832 v h) b79 (neg2 b57) b179 b177 b5
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b304 : ¬ v 304 := u7x0 (d12715 v h) b207 (neg2 b36) b208 (neg2 b102) b242 (neg2 b69)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b352 : ¬ v 352 := u3x0 (d13653 v h) b208 (neg2 b69)
  have b194 : ¬ v 194 := u2x0 h.g11.c971 b100
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b348 : ¬ v 348 := u2x0 h.g21.c1845 (neg2 b62)
  have b300 : ¬ v 300 := u2x0 h.g17.c1473 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b10 : v 10 := u6x3 (d9884 v h) b81 (neg2 b72) b254 b252 b253
  have b21 : ¬ v 21 := u4x3 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b17)
  have b25 : ¬ v 25 := u4x2 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b29)
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b117 : v 117 := u6x3 (d9793 v h) b58 (neg2 b74) b119 b25 b118
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b30 : v 30 := u2x1 h.g7.c677 (neg2 b117)
  have b2 : ¬ v 2 := u12x0 (d14128 v h) (neg2 b24) b373 b81 (neg2 b13) (neg2 b8) (neg2 b18) b20 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b138 : v 138 := u4x1 (d11432 v h) b2 (neg2 b84) b136
  have b411 : v 411 := u3x0 (d10454 v h) (neg2 b443) (neg2 b138)
  have b382 : ¬ v 382 := u4x1 (d12819 v h) (neg2 b411) (neg2 b24) (neg2 b17)
  have b66 : v 66 := u2x1 h.g37.c3247 b382
  have b32 : v 32 := u3x2 h.g28.c2433 (neg2 b476) (neg2 b66)
  have b40 : ¬ v 40 := u4x3 h.g5.c447 (neg2 b30) (neg2 b32) (neg2 b38)
  have b508 : ¬ v 508 := u3x0 h.g29.c2559 (neg2 b66) b40
  have b86 : ¬ v 86 := u12x0 (d6374 v h) b508 b303 b351 b21 b304 b352 b301 b349 b507 b348 b300
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b188 : v 188 := u6x3 (d9841 v h) b79 (neg2 b74) b189 b187 b27
  have b193 : v 193 := u6x2 (d9844 v h) b79 (neg2 b75) b194 b35 b192
  have b31 : v 31 := u2x1 h.g11.c956 (neg2 b188)
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  exact u4x4 h.g5.c446 (neg2 b30) (neg2 b31) (neg2 b38) (neg2 b39)

theorem d14150 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 18 ∨ v 20 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b378 : ¬ v 378 := u7x0 (d14143 v h) (neg2 b18) b20 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b476 : v 476 := u5x0 (d14093 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b5 : ¬ v 5 := u4x0 (d13879 v h) (neg2 b6) (neg2 b17) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b8 : v 8 := u8x0 (d14148 v h) b19 b378 b20 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b443 : v 443 := u12x3 (d14086 v h) b35 (neg2 b102) b444 b339 b291 b337 b289 b336 b288 b5 (neg2 b84)
  have b3 : ¬ v 3 := u8x0 (d14149 v h) b19 (neg2 b18) b20 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b138 : ¬ v 138 := u3x2 (d10454 v h) b411 (neg2 b443)
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  exact u3x3 (d10443 v h) (neg2 b69) b137 b138

theorem d14151 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ v 20 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b476 : v 476 := u5x0 (d14093 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b5 : ¬ v 5 := u4x0 (d13879 v h) (neg2 b6) (neg2 b17) (neg2 b69)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b108 : ¬ v 108 := u2x0 h.g7.c650 b91
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b378 : ¬ v 378 := u7x0 (d14143 v h) (neg2 b18) b20 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b81 : ¬ v 81 := u2x1 h.g27.c2406 b378
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b24 : v 24 := u8x0 (d14144 v h) b81 b20 (neg2 b73) b80 b257 (neg2 b17) (neg2 b69)
  have b19 : v 19 := u7x0 (d14150 v h) (neg2 b18) b20 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b16 : ¬ v 16 := u4x1 h.g2.c186 (neg2 b6) (neg2 b19) (neg2 b24)
  have b3 : ¬ v 3 := u4x0 h.g2.c170 (neg2 b6) (neg2 b17) (neg2 b19)
  have b109 : ¬ v 109 := u2x0 h.g7.c655 b16
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b107 : v 107 := u6x5 (d9784 v h) b58 (neg2 b72) b109 b108 b3
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b12 : v 12 := u2x1 h.g7.c649 (neg2 b107)
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b35 : ¬ v 35 := u4x2 h.g2.c240 (neg2 b6) (neg2 b12) (neg2 b38)
  have b339 : ¬ v 339 := u4x0 (d11567 v h) (neg2 b138) (neg2 b173) (neg2 b18)
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  have b443 : ¬ v 443 := u3x1 (d10454 v h) b411 (neg2 b138)
  exact u12x12 (d14086 v h) b35 (neg2 b102) b444 b443 b339 b291 b337 b289 b336 b288 b5 (neg2 b84)

theorem d14152 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b476 : v 476 := u5x0 (d14093 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b5 : ¬ v 5 := u4x0 (d13879 v h) (neg2 b6) (neg2 b17) (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b18 : ¬ v 18 := u6x0 (d14151 v h) b20 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b329 : ¬ v 329 := u8x0 (d11247 v h) b19 b443 b575 (neg2 b93) b576 b444 b18
  have b281 : ¬ v 281 := u8x0 (d13446 v h) b576 b444 b18 b443 b575 b19 (neg2 b93)
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b375 : ¬ v 375 := u4x0 (d12480 v h) (neg2 b137) (neg2 b69) b414
  have b374 : ¬ v 374 := u5x2 (d10501 v h) b414 b413 (neg2 b69) (neg2 b137)
  have b411 : v 411 := u4x3 (d10417 v h) b60 b414 b413
  have b58 : ¬ v 58 := u3x0 (d9261 v h) b375 b374
  have b81 : ¬ v 81 := u2x1 h.g24.c2163 (neg2 b411)
  have b35 : v 35 := u10x1 (d14126 v h) (neg2 b411) b339 b291 b443 (neg2 b102) b444 (neg2 b62) b5 (neg2 b84)
  have b24 : v 24 := u8x0 (d14144 v h) b81 b20 (neg2 b73) b80 b257 (neg2 b17) (neg2 b69)
  have b8 : ¬ v 8 := u4x1 h.g2.c238 (neg2 b6) (neg2 b35) (neg2 b36)
  exact u11x11 (d14147 v h) (neg2 b3) b217 b8 (neg2 b24) b81 b58 b208 b33 (neg2 b6) (neg2 b17) (neg2 b69)

theorem d14153 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ ¬ v 63 ∨ v 10 ∨ v 4 ∨ v 543 ∨ v 411 ∨ v 8 ∨ v 35 ∨ ¬ v 62 ∨ v 507 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b138 : ¬ v 138 := u4x1 (d13658 v h) (neg2 b444) b411 b60
  have b508 : ¬ v 508 := u3x0 h.g29.c2555 (neg2 b61) b35
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : ¬ v 85 := u10x9 (d13573 v h) b411 (neg2 b63) b508 b8 b10 (neg2 b62) b543 b507 b4
  exact u2x2 h.g8.c760 (neg2 b137) b85

theorem d14154 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ ¬ v 38 ∨ v 134 ∨ v 129 ∨ v 7 ∨ ¬ v 36 ∨ v 49 ∨ v 41 ∨ ¬ v 378 ∨ ¬ v 62 ∨ v 91 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : ¬ v 58 := fun z => rejected (Or.inl z)
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b134 : ¬ v 134 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b129 : ¬ v 129 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b77 : v 77 := u2x0 h.g18.c1655 (neg2 b62)
  have b76 : v 76 := u2x0 h.g14.c1283 (neg2 b62)
  have b133 : ¬ v 133 := u2x0 h.g8.c720 b91
  have b128 : ¬ v 128 := u2x0 h.g8.c706 b91
  have b127 : v 127 := u6x2 (d9800 v h) b58 (neg2 b76) b128 b129 b41
  have b132 : v 132 := u6x2 (d9804 v h) b58 (neg2 b77) b133 b49 b134
  have b46 : v 46 := u2x1 h.g8.c705 (neg2 b127)
  have b54 : v 54 := u2x1 h.g8.c719 (neg2 b132)
  have b44 : ¬ v 44 := u4x2 h.g6.c524 (neg2 b36) (neg2 b38) (neg2 b46)
  have b52 : ¬ v 52 := u4x2 h.g6.c552 (neg2 b36) (neg2 b38) (neg2 b54)
  have b393 : ¬ v 393 := u2x0 h.g23.c2100 b44
  have b394 : ¬ v 394 := u2x0 h.g23.c2103 b52
  exact u5x5 (d9719 v h) (neg2 b62) (neg2 b378) b393 b394 b7

theorem d14155 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ v 444 ∨ v 443 ∨ v 339 ∨ v 291 ∨ ¬ v 102 ∨ v 35 ∨ ¬ v 62 ∨ v 5 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  exact u12x12 (d14086 v h) b35 (neg2 b102) b444 b443 b339 b291 b337 b289 b336 b288 b5 (neg2 b84)

theorem d14156 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 38 ∨ v 58 ∨ ¬ v 36 ∨ v 208 ∨ v 49 ∨ v 41 ∨ ¬ v 378 ∨ ¬ v 62 ∨ v 91 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b98 : ¬ v 98 := u5x0 (d10323 v h) b7 b208 b207 b206
  have b129 : ¬ v 129 := u2x0 h.g8.c709 b98
  have b134 : ¬ v 134 := u2x0 h.g8.c723 b98
  exact u11x11 (d14154 v h) b58 (neg2 b38) b134 b129 b7 (neg2 b36) b49 b41 (neg2 b378) (neg2 b62) b91

theorem d14157 (v : Nat → Prop) (h : Inputs v) : v 81 ∨ ¬ v 3 ∨ v 443 ∨ v 8 ∨ v 19 ∨ v 35 ∨ ¬ v 378 ∨ v 259 ∨ ¬ v 18 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 5 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : ¬ v 81 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b259 : ¬ v 259 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b273 : ¬ v 273 := u2x0 h.g14.c1272 b95
  have b268 : ¬ v 268 := u2x0 h.g14.c1258 b95
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b475 : ¬ v 475 := u4x0 (d13466 v h) (neg2 b17) (neg2 b18) (neg2 b376)
  have b539 : ¬ v 539 := u4x0 (d11399 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b342 : ¬ v 342 := u2x0 h.g20.c1800 (neg2 b62)
  have b77 : v 77 := u2x0 h.g18.c1655 (neg2 b62)
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b294 : ¬ v 294 := u2x0 h.g16.c1428 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b76 : v 76 := u2x0 h.g14.c1283 (neg2 b62)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b272 : ¬ v 272 := u2x0 h.g14.c1269 b88
  have b267 : ¬ v 267 := u2x0 h.g14.c1255 b88
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b21 : v 21 := u6x3 (d9888 v h) b81 (neg2 b73) b259 b257 b258
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b41 : ¬ v 41 := u9x0 (d11921 v h) (neg2 b16) b268 (neg2 b21) b267 (neg2 b3) (neg2 b17) b81 (neg2 b76)
  have b49 : ¬ v 49 := u9x0 (d11920 v h) (neg2 b16) b273 (neg2 b21) b272 (neg2 b3) (neg2 b17) b81 (neg2 b77)
  have b513 : ¬ v 513 := u2x0 h.g29.c2582 b41
  have b514 : ¬ v 514 := u2x0 h.g29.c2585 b49
  have b63 : v 63 := u4x0 (d9770 v h) b513 b514 b33
  have b59 : ¬ v 59 := u4x0 (d9771 v h) b513 b514 b33
  have b444 : ¬ v 444 := u11x0 (d14153 v h) (neg2 b63) b10 b4 b543 b411 b8 b35 (neg2 b62) b507 (neg2 b69)
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b36 : v 36 := u13x0 (d13807 v h) b444 b8 b443 (neg2 b102) b343 b342 b295 b294 b475 (neg2 b18) (neg2 b20) (neg2 b69)
  have b58 : ¬ v 58 := u10x0 (d14155 v h) b444 b443 b339 b291 (neg2 b102) b35 (neg2 b62) b5 (neg2 b84)
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b7 : v 7 := u11x0 (d14156 v h) (neg2 b38) b58 (neg2 b36) b208 b49 b41 (neg2 b378) (neg2 b62) b91 (neg2 b69)
  have b2 : ¬ v 2 := u4x0 h.g0.c37 (neg2 b7) (neg2 b18) (neg2 b20)
  have b1 : ¬ v 1 := u4x0 h.g0.c31 (neg2 b7) (neg2 b17) (neg2 b20)
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  have b540 : v 540 := u7x2 (d14106 v h) b1 b2 b59 b411 b539 (neg2 b69)
  exact u3x3 h.g31.c2683 (neg2 b540) (neg2 b63) b9

theorem d14158 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ v 443 ∨ v 411 ∨ v 19 ∨ v 35 ∨ ¬ v 378 ∨ v 24 ∨ ¬ v 18 ∨ ¬ v 20 ∨ ¬ v 62 ∨ v 33 ∨ v 5 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inl z))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b612 : ¬ v 612 := u2x0 h.g39.c3436 (neg2 b81)
  have b508 : ¬ v 508 := u2x0 h.g29.c2552 (neg2 b81)
  have b379 : v 379 := u2x0 h.g29.c2532 (neg2 b81)
  have b547 : ¬ v 547 := u2x0 h.g31.c2749 (neg2 b81)
  have b444 : v 444 := u10x6 (d14132 v h) (neg2 b81) b35 b339 b291 b443 (neg2 b102) (neg2 b62) b5 (neg2 b84)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b138 : ¬ v 138 := u4x1 (d13658 v h) (neg2 b444) b411 b60
  have b373 : ¬ v 373 := u3x0 h.g23.c2050 (neg2 b61) b5
  have b540 : ¬ v 540 := u3x0 h.g31.c2681 (neg2 b61) b5
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b9 : v 9 := u8x1 (d12961 v h) b33 (neg2 b379) b508 b540 b373 b1 (neg2 b84)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b178 : v 178 := u6x5 (d9832 v h) b79 (neg2 b57) b179 b177 b5
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  have b86 : ¬ v 86 := u8x4 (d10548 v h) b23 b24 (neg2 b444) b547 (neg2 b93) b19 (neg2 b102)
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b193 : v 193 := u6x2 (d9844 v h) b79 (neg2 b75) b194 b35 b192
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b37 : ¬ v 37 := u4x2 h.g1.c108 (neg2 b9) (neg2 b13) (neg2 b39)
  have b34 : ¬ v 34 := u4x2 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b39)
  exact u11x11 (d12208 v h) b373 (neg2 b378) b7 (neg2 b137) b37 b33 b612 b508 b34 (neg2 b102) (neg2 b69)

theorem d14159 (v : Nat → Prop) (h : Inputs v) : v 337 ∨ ¬ v 382 ∨ ¬ v 12 ∨ ¬ v 16 ∨ v 22 ∨ v 444 ∨ v 443 ∨ v 339 ∨ v 291 ∨ ¬ v 102 ∨ v 35 ∨ v 24 ∨ ¬ v 62 ∨ v 5 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b337 : ¬ v 337 := fun z => rejected (Or.inl z)
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b61 : ¬ v 61 := u11x0 (d14075 v h) b336 b288 b444 b291 b339 b443 b340 b292 b5 (neg2 b84)
  have b289 : v 289 := u12x7 (d14086 v h) b35 (neg2 b102) b444 b443 b339 b291 b337 b336 b288 b5 (neg2 b84)
  have b335 : ¬ v 335 := u7x4 (d10079 v h) b5 (neg2 b84) b340 b337 b339 b336
  have b82 : v 82 := u2x1 h.g16.c1394 (neg2 b289)
  have b466 : ¬ v 466 := u2x0 h.g27.c2375 b335
  have b474 : ¬ v 474 := u2x0 h.g27.c2397 b335
  have b380 : v 380 := u2x0 h.g30.c2659 (neg2 b82)
  have b465 : v 465 := u5x4 (d9940 v h) b61 (neg2 b380) b22 b466
  have b473 : v 473 := u5x3 (d9948 v h) b61 (neg2 b382) b24 b474
  have b46 : v 46 := u2x1 h.g27.c2374 (neg2 b465)
  have b48 : v 48 := u2x1 h.g27.c2396 (neg2 b473)
  exact u4x4 h.g3.c279 (neg2 b12) (neg2 b16) (neg2 b46) (neg2 b48)

theorem d14160 (v : Nat → Prop) (h : Inputs v) : v 287 ∨ ¬ v 380 ∨ ¬ v 382 ∨ ¬ v 12 ∨ ¬ v 16 ∨ v 22 ∨ v 61 ∨ v 24 := by
  apply Classical.byContradiction
  intro rejected
  have b287 : ¬ v 287 := fun z => rejected (Or.inl z)
  have b380 : v 380 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b465 : ¬ v 465 := u2x0 h.g27.c2372 b287
  have b473 : ¬ v 473 := u2x0 h.g27.c2394 b287
  have b466 : v 466 := u5x3 (d9940 v h) b61 (neg2 b380) b22 b465
  have b474 : v 474 := u5x4 (d9948 v h) b61 (neg2 b382) b24 b473
  have b54 : v 54 := u2x1 h.g27.c2377 (neg2 b466)
  have b56 : v 56 := u2x1 h.g27.c2399 (neg2 b474)
  exact u4x4 h.g3.c307 (neg2 b12) (neg2 b16) (neg2 b54) (neg2 b56)

theorem d14161 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 16 ∨ ¬ v 30 ∨ v 213 ∨ v 22 ∨ v 59 ∨ v 208 ∨ v 444 ∨ v 3 ∨ v 443 ∨ v 19 ∨ v 35 ∨ v 24 ∨ ¬ v 18 ∨ ¬ v 476 ∨ v 5 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b61 : ¬ v 61 := u11x0 (d14075 v h) b336 b288 b444 b291 b339 b443 b340 b292 b5 (neg2 b84)
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b58 : ¬ v 58 := u10x0 (d14155 v h) b444 b443 b339 b291 (neg2 b102) b35 (neg2 b62) b5 (neg2 b84)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b539 : ¬ v 539 := u4x0 (d11399 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b108 : ¬ v 108 := u2x0 h.g7.c650 b91
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b98 : ¬ v 98 := u5x0 (d10323 v h) b7 b208 b207 b206
  have b214 : v 214 := u6x5 (d9856 v h) b80 (neg2 b57) b7 b213 b212
  have b109 : ¬ v 109 := u2x0 h.g7.c653 b98
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b107 : v 107 := u6x5 (d9784 v h) b58 (neg2 b72) b109 b108 b3
  have b12 : v 12 := u2x1 h.g7.c649 (neg2 b107)
  have b11 : ¬ v 11 := u4x0 h.g0.c27 (neg2 b15) (neg2 b12) (neg2 b16)
  have b32 : ¬ v 32 := u4x3 h.g2.c223 (neg2 b12) (neg2 b16) (neg2 b30)
  have b2 : v 2 := u7x2 (d13696 v h) b11 b3 b540 b373 b539 (neg2 b69)
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b337 : v 337 := u15x0 (d14159 v h) (neg2 b382) (neg2 b12) (neg2 b16) b22 b444 b443 b339 b291 (neg2 b102) b35 b24 (neg2 b62) b5 (neg2 b84)
  have b83 : v 83 := u2x1 h.g20.c1766 (neg2 b337)
  have b380 : v 380 := u2x0 h.g30.c2660 (neg2 b83)
  have b287 : v 287 := u8x0 (d14160 v h) (neg2 b380) (neg2 b382) (neg2 b12) (neg2 b16) b22 b61 b24
  have b389 : ¬ v 389 := u2x0 h.g23.c2088 (neg2 b287)
  have b542 : v 542 := u6x2 (d10129 v h) b5 (neg2 b287) b540 b539 (neg2 b84)
  have b390 : v 390 := u5x2 (d9716 v h) b59 (neg2 b377) b5 b389
  have b323 : ¬ v 323 := u3x1 h.g31.c2695 (neg2 b542) b1
  exact u2x2 h.g23.c2090 (neg2 b390) b323

theorem d14162 (v : Nat → Prop) (h : Inputs v) : v 443 ∨ v 8 ∨ v 19 ∨ v 35 ∨ ¬ v 378 ∨ v 24 ∨ ¬ v 18 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 5 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b443 : ¬ v 443 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b475 : ¬ v 475 := u4x0 (d13466 v h) (neg2 b17) (neg2 b18) (neg2 b376)
  have b539 : ¬ v 539 := u4x0 (d11399 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b342 : ¬ v 342 := u2x0 h.g20.c1800 (neg2 b62)
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b294 : ¬ v 294 := u2x0 h.g16.c1428 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b81 : ¬ v 81 := u14x0 (d14158 v h) b443 b411 b19 b35 (neg2 b378) b24 (neg2 b18) (neg2 b20) (neg2 b62) b33 b5 (neg2 b17) (neg2 b69)
  have b21 : v 21 := u6x3 (d9888 v h) b81 (neg2 b73) b259 b257 b258
  have b3 : ¬ v 3 := u15x1 (d14157 v h) b81 b443 b8 b19 b35 (neg2 b378) b259 (neg2 b18) (neg2 b20) (neg2 b476) b33 b5 (neg2 b17) (neg2 b69)
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b444 : ¬ v 444 := u4x0 (d13658 v h) (neg2 b138) b411 b60
  have b218 : ¬ v 218 := u2x0 h.g12.c1079 (neg2 b92)
  have b208 : ¬ v 208 := u3x0 h.g12.c1045 (neg2 b92) b8
  have b36 : v 36 := u13x0 (d13807 v h) b444 b8 b443 (neg2 b102) b343 b342 b295 b294 b475 (neg2 b18) (neg2 b20) (neg2 b69)
  have b58 : ¬ v 58 := u10x0 (d14155 v h) b444 b443 b339 b291 (neg2 b102) b35 (neg2 b62) b5 (neg2 b84)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x2 (d10535 v h) b208 (neg2 b138) b207
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b94 : ¬ v 94 := u3x1 h.g9.c770 (neg2 b138) b26
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b117 : v 117 := u6x3 (d9793 v h) b58 (neg2 b74) b119 b25 b118
  have b22 : ¬ v 22 := u4x1 h.g4.c356 (neg2 b20) (neg2 b36) (neg2 b38)
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b30 : v 30 := u2x1 h.g7.c677 (neg2 b117)
  have b219 : v 219 := u6x3 (d9860 v h) b80 (neg2 b72) b218 b8 b217
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b7 : v 7 := u18x0 (d14161 v h) (neg2 b16) (neg2 b30) b213 b22 b59 b208 b444 b3 b443 b19 b35 b24 (neg2 b18) (neg2 b476) b5 (neg2 b17) (neg2 b69)
  have b2 : ¬ v 2 := u4x0 h.g0.c37 (neg2 b7) (neg2 b18) (neg2 b20)
  have b1 : ¬ v 1 := u4x0 h.g0.c31 (neg2 b7) (neg2 b17) (neg2 b20)
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  have b540 : v 540 := u7x2 (d14106 v h) b1 b2 b59 b411 b539 (neg2 b69)
  have b63 : v 63 := u8x0 (d13819 v h) b9 b1 b33 b34 (neg2 b18) (neg2 b17) (neg2 b69)
  exact u3x3 h.g31.c2683 (neg2 b540) (neg2 b63) b9

theorem d14163 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 19 ∨ v 35 ∨ ¬ v 378 ∨ v 24 ∨ ¬ v 18 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 5 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b369 : ¬ v 369 := u3x0 h.g22.c2011 (neg2 b93) b24
  have b321 : ¬ v 321 := u3x0 h.g18.c1639 (neg2 b93) b24
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b539 : ¬ v 539 := u4x0 (d11399 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b366 : ¬ v 366 := u2x0 h.g22.c1982 (neg2 b62)
  have b318 : ¬ v 318 := u2x0 h.g18.c1610 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b443 : v 443 := u13x0 (d14162 v h) b8 b19 b35 (neg2 b378) b24 (neg2 b18) (neg2 b20) (neg2 b476) b33 b5 (neg2 b17) (neg2 b69)
  have b82 : ¬ v 82 := u2x1 h.g26.c2290 (neg2 b443)
  have b81 : ¬ v 81 := u2x1 h.g26.c2289 (neg2 b443)
  have b83 : ¬ v 83 := u2x1 h.g26.c2291 (neg2 b443)
  have b138 : ¬ v 138 := u3x2 (d10454 v h) b411 (neg2 b443)
  have b319 : ¬ v 319 := u2x0 h.g18.c1621 b82
  have b21 : v 21 := u6x3 (d9888 v h) b81 (neg2 b73) b259 b257 b258
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b89 : ¬ v 89 := u5x0 (d11592 v h) (neg2 b137) (neg2 b69) (neg2 b18) (neg2 b17)
  have b90 : ¬ v 90 := u5x0 (d11611 v h) (neg2 b69) (neg2 b137) (neg2 b17) (neg2 b18)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b317 : ¬ v 317 := u5x1 (d10056 v h) b89 b318 b319 b321
  have b365 : ¬ v 365 := u5x1 (d10112 v h) b90 b367 b366 b369
  have b612 : ¬ v 612 := u11x3 (d11598 v h) (neg2 b62) b9 (neg2 b21) b7 (neg2 b20) b1 (neg2 b84) b507 b539 (neg2 b17)
  have b614 : v 614 := u4x1 (d10271 v h) b317 b612 (neg2 b102)
  exact u2x2 h.g39.c3452 (neg2 b614) b365

theorem d14164 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 35 ∨ ¬ v 378 ∨ v 24 ∨ ¬ v 18 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 5 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b8 : v 8 := u12x0 (d14163 v h) b19 b35 (neg2 b378) b24 (neg2 b18) (neg2 b20) (neg2 b476) b33 b5 (neg2 b17) (neg2 b69)
  have b3 : ¬ v 3 := u4x0 h.g2.c171 (neg2 b8) (neg2 b17) (neg2 b20)
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b443 : ¬ v 443 := u3x1 (d10454 v h) b411 (neg2 b138)
  have b444 : ¬ v 444 := u4x0 (d13658 v h) (neg2 b138) b411 b60
  have b81 : ¬ v 81 := u14x0 (d14158 v h) b443 b411 b19 b35 (neg2 b378) b24 (neg2 b18) (neg2 b20) (neg2 b62) b33 b5 (neg2 b17) (neg2 b69)
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b58 : ¬ v 58 := u10x0 (d14155 v h) b444 b443 b339 b291 (neg2 b102) b35 (neg2 b62) b5 (neg2 b84)
  have b21 : v 21 := u6x3 (d9888 v h) b81 (neg2 b73) b259 b257 b258
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x2 (d10535 v h) b208 (neg2 b138) b207
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b94 : ¬ v 94 := u3x1 h.g9.c770 (neg2 b138) b26
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b117 : v 117 := u6x3 (d9793 v h) b58 (neg2 b74) b119 b25 b118
  have b22 : ¬ v 22 := u4x1 h.g4.c356 (neg2 b20) (neg2 b36) (neg2 b38)
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b30 : v 30 := u2x1 h.g7.c677 (neg2 b117)
  have b7 : v 7 := u18x0 (d14161 v h) (neg2 b16) (neg2 b30) b213 b22 b59 b208 b444 b3 b443 b19 b35 b24 (neg2 b18) (neg2 b476) b5 (neg2 b17) (neg2 b69)
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  exact u9x9 (d6796 v h) b81 b247 b252 b95 (neg2 b62) (neg2 b7) b10 b9 (neg2 b8)

theorem d14165 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 508 ∨ ¬ v 16 ∨ v 22 ∨ v 59 ∨ ¬ v 38 ∨ v 213 ∨ v 208 ∨ v 3 ∨ v 35 ∨ v 24 ∨ ¬ v 18 ∨ ¬ v 476 ∨ v 5 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b443 : ¬ v 443 := u3x1 (d10454 v h) b411 (neg2 b138)
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b339 : ¬ v 339 := u4x0 (d11567 v h) (neg2 b138) (neg2 b173) (neg2 b18)
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b444 : ¬ v 444 := u4x0 (d13658 v h) (neg2 b138) b411 b60
  have b61 : ¬ v 61 := u11x0 (d14075 v h) b336 b288 b444 b291 b339 b443 b340 b292 b5 (neg2 b84)
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b58 : ¬ v 58 := u10x0 (d14155 v h) b444 b443 b339 b291 (neg2 b102) b35 (neg2 b62) b5 (neg2 b84)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b539 : ¬ v 539 := u4x0 (d11399 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b108 : ¬ v 108 := u2x0 h.g7.c650 b91
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b98 : ¬ v 98 := u5x0 (d10323 v h) b7 b208 b207 b206
  have b214 : v 214 := u6x5 (d9856 v h) b80 (neg2 b57) b7 b213 b212
  have b109 : ¬ v 109 := u2x0 h.g7.c653 b98
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b107 : v 107 := u6x5 (d9784 v h) b58 (neg2 b72) b109 b108 b3
  have b12 : v 12 := u2x1 h.g7.c649 (neg2 b107)
  have b40 : ¬ v 40 := u4x3 h.g3.c251 (neg2 b12) (neg2 b16) (neg2 b38)
  have b11 : ¬ v 11 := u4x0 h.g0.c27 (neg2 b15) (neg2 b12) (neg2 b16)
  have b66 : ¬ v 66 := u3x1 h.g29.c2559 (neg2 b508) b40
  have b2 : v 2 := u7x2 (d13696 v h) b11 b3 b540 b373 b539 (neg2 b69)
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b337 : v 337 := u15x0 (d14159 v h) (neg2 b382) (neg2 b12) (neg2 b16) b22 b444 b443 b339 b291 (neg2 b102) b35 b24 (neg2 b62) b5 (neg2 b84)
  have b83 : v 83 := u2x1 h.g20.c1766 (neg2 b337)
  have b380 : v 380 := u2x0 h.g30.c2660 (neg2 b83)
  have b287 : v 287 := u8x0 (d14160 v h) (neg2 b380) (neg2 b382) (neg2 b12) (neg2 b16) b22 b61 b24
  have b389 : ¬ v 389 := u2x0 h.g23.c2088 (neg2 b287)
  have b542 : v 542 := u6x2 (d10129 v h) b5 (neg2 b287) b540 b539 (neg2 b84)
  have b390 : v 390 := u5x2 (d9716 v h) b59 (neg2 b377) b5 b389
  have b323 : ¬ v 323 := u3x1 h.g31.c2695 (neg2 b542) b1
  exact u2x2 h.g23.c2090 (neg2 b390) b323

theorem d14166 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 378 ∨ v 24 ∨ ¬ v 18 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b475 : ¬ v 475 := u4x0 (d13466 v h) (neg2 b17) (neg2 b18) (neg2 b376)
  have b539 : ¬ v 539 := u4x0 (d11399 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b20 : v 20 := u5x0 (d14152 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b476 : v 476 := u5x0 (d14093 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b342 : ¬ v 342 := u2x0 h.g20.c1800 (neg2 b62)
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b294 : ¬ v 294 := u2x0 h.g16.c1428 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b5 : ¬ v 5 := u4x0 (d13879 v h) (neg2 b6) (neg2 b17) (neg2 b69)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b19 : v 19 := u11x0 (d14164 v h) b35 (neg2 b378) b24 (neg2 b18) (neg2 b20) (neg2 b476) b33 b5 (neg2 b17) (neg2 b69)
  have b3 : ¬ v 3 := u4x0 h.g2.c170 (neg2 b6) (neg2 b17) (neg2 b19)
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b8 : ¬ v 8 := u4x1 h.g2.c182 (neg2 b6) (neg2 b19) (neg2 b20)
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b571 : ¬ v 571 := u2x0 (d8450 v h) b3
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b339 : ¬ v 339 := u4x0 (d11567 v h) (neg2 b138) (neg2 b173) (neg2 b18)
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  have b443 : ¬ v 443 := u3x1 (d10454 v h) b411 (neg2 b138)
  have b444 : ¬ v 444 := u4x0 (d13658 v h) (neg2 b138) b411 b60
  have b94 : ¬ v 94 := u5x0 (d13677 v h) (neg2 b19) (neg2 b138) (neg2 b18) (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1045 (neg2 b92) b8
  have b36 : v 36 := u13x0 (d13807 v h) b444 b8 b443 (neg2 b102) b343 b342 b295 b294 b475 (neg2 b18) (neg2 b20) (neg2 b69)
  have b81 : ¬ v 81 := u10x0 (d14132 v h) b35 b339 b291 b443 (neg2 b102) b444 (neg2 b62) b5 (neg2 b84)
  have b58 : ¬ v 58 := u10x0 (d14155 v h) b444 b443 b339 b291 (neg2 b102) b35 (neg2 b62) b5 (neg2 b84)
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b29 : v 29 := u4x2 (d10535 v h) b208 (neg2 b138) b207
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b21 : v 21 := u6x3 (d9888 v h) b81 (neg2 b73) b259 b257 b258
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b10 : ¬ v 10 := u4x1 h.g2.c183 (neg2 b6) (neg2 b19) (neg2 b21)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b347 : ¬ v 347 := u11x0 (d13772 v h) b33 b34 b10 b4 (neg2 b92) b571 b411 (neg2 b18) (neg2 b17) b60
  have b22 : ¬ v 22 := u4x1 h.g4.c356 (neg2 b20) (neg2 b36) (neg2 b38)
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b63 : v 63 := u7x2 (d13506 v h) b347 b33 b34 (neg2 b17) (neg2 b18) (neg2 b376)
  have b612 : ¬ v 612 := u3x0 h.g39.c3441 (neg2 b63) b37
  have b508 : v 508 := u9x0 (d13822 v h) b612 b347 b37 b34 (neg2 b102) b411 b507 b60
  have b7 : v 7 := u16x0 (d14165 v h) (neg2 b508) (neg2 b16) b22 b59 (neg2 b38) b213 b208 b3 b35 b24 (neg2 b18) (neg2 b476) b5 (neg2 b17) (neg2 b69)
  have b2 : ¬ v 2 := u4x0 h.g0.c37 (neg2 b7) (neg2 b18) (neg2 b20)
  have b1 : ¬ v 1 := u4x0 h.g0.c31 (neg2 b7) (neg2 b17) (neg2 b20)
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  have b540 : v 540 := u7x2 (d14106 v h) b1 b2 b59 b411 b539 (neg2 b69)
  exact u3x3 h.g31.c2683 (neg2 b540) (neg2 b63) b9

theorem d14167 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ v 152 ∨ v 154 ∨ v 334 ∨ v 286 ∨ v 26 ∨ v 90 ∨ ¬ v 85 ∨ v 4 ∨ ¬ v 62 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inl z))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b334 : ¬ v 334 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b286 : ¬ v 286 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b330 : ¬ v 330 := u2x0 h.g19.c1710 (neg2 b62)
  have b282 : ¬ v 282 := u2x0 h.g15.c1338 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b153 : ¬ v 153 := u2x0 h.g9.c817 (neg2 b94)
  have b333 : ¬ v 333 := u3x0 h.g19.c1740 (neg2 b94) b26
  have b285 : ¬ v 285 := u3x0 h.g15.c1368 (neg2 b94) b26
  have b78 : v 78 := u6x0 (d9817 v h) (neg2 b74) b154 b153 b152 b26
  have b414 : v 414 := u7x4 (d12166 v h) (neg2 b78) b286 b4 b285 (neg2 b85) b282
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  exact u6x6 (d10070 v h) b90 b334 b331 (neg2 b329) b333 b330

theorem d14168 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 15 ∨ ¬ v 58 ∨ ¬ v 16 ∨ ¬ v 102 ∨ v 575 ∨ v 576 ∨ ¬ v 61 ∨ ¬ v 35 ∨ ¬ v 6 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b13 : ¬ v 13 := u4x0 h.g0.c28 (neg2 b15) (neg2 b14) (neg2 b16)
  have b39 : ¬ v 39 := u4x3 h.g2.c241 (neg2 b6) (neg2 b14) (neg2 b35)
  have b313 : ¬ v 313 := u3x0 h.g18.c1577 (neg2 b58) b13
  have b361 : ¬ v 361 := u3x0 h.g22.c1949 (neg2 b58) b13
  have b364 : ¬ v 364 := u3x0 h.g22.c1975 (neg2 b102) b39
  have b316 : ¬ v 316 := u3x0 h.g18.c1603 (neg2 b102) b39
  exact u10x10 (d6587 v h) (neg2 b84) b316 b364 b313 b361 b13 b575 b576 (neg2 b61) (neg2 b93)

theorem d14169 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ v 325 ∨ v 277 ∨ ¬ v 58 ∨ ¬ v 102 ∨ v 89 ∨ ¬ v 137 ∨ v 324 ∨ v 276 ∨ v 33 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b325 : ¬ v 325 := fun z => rejected (Or.inr (Or.inl z))
  have b277 : ¬ v 277 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b324 : ¬ v 324 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b276 : ¬ v 276 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b279 : ¬ v 279 := u3x0 h.g15.c1324 (neg2 b95) b33
  have b327 : ¬ v 327 := u3x0 h.g19.c1696 (neg2 b95) b33
  have b275 : ¬ v 275 := u6x5 (d10007 v h) b89 b280 b277 b276 b279
  have b323 : ¬ v 323 := u7x0 (d12103 v h) (neg2 b137) b327 (neg2 b69) b328 b324 b325
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  exact u3x3 (d9261 v h) (neg2 b58) b375 b374

theorem d14170 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 310 ∨ v 358 ∨ v 22 ∨ v 12 ∨ ¬ v 85 ∨ v 543 ∨ v 544 ∨ ¬ v 62 ∨ ¬ v 93 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inl z))
  have b358 : ¬ v 358 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b354 : ¬ v 354 := u2x0 h.g21.c1890 (neg2 b62)
  have b306 : ¬ v 306 := u2x0 h.g17.c1518 (neg2 b62)
  have b307 : ¬ v 307 := u3x0 h.g17.c1532 (neg2 b78) b12
  have b355 : ¬ v 355 := u3x0 h.g21.c1904 (neg2 b78) b12
  have b305 : ¬ v 305 := u6x3 (d10044 v h) b22 (neg2 b93) b310 b307 b306
  have b353 : ¬ v 353 := u6x4 (d10100 v h) b22 (neg2 b93) b354 b355 b358
  have b546 : v 546 := u5x1 (d10135 v h) b305 b544 b543 (neg2 b85)
  exact u2x2 h.g31.c2735 (neg2 b546) b353

theorem d14171 (v : Nat → Prop) (h : Inputs v) : v 83 ∨ v 364 ∨ ¬ v 92 ∨ v 358 ∨ ¬ v 58 ∨ v 22 ∨ v 12 ∨ v 90 ∨ v 572 ∨ ¬ v 62 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b83 : ¬ v 83 := fun z => rejected (Or.inl z)
  have b364 : ¬ v 364 := fun z => rejected (Or.inr (Or.inl z))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b358 : ¬ v 358 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b572 : ¬ v 572 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b360 : ¬ v 360 := u2x0 h.g22.c1936 (neg2 b62)
  have b354 : ¬ v 354 := u2x0 h.g21.c1890 (neg2 b62)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b355 : ¬ v 355 := u2x0 h.g21.c1901 b83
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b353 : ¬ v 353 := u6x4 (d10100 v h) b22 (neg2 b93) b354 b355 b358
  have b359 : ¬ v 359 := u5x2 (d10105 v h) b90 b364 b361 b360
  have b542 : ¬ v 542 := u2x0 h.g31.c2694 b353
  have b574 : ¬ v 574 := u2x0 h.g34.c3032 b359
  exact u7x7 (d11360 v h) (neg2 b58) (neg2 b84) b574 b542 b572 b12 (neg2 b92)

theorem d14172 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ ¬ v 16 ∨ v 334 ∨ v 286 ∨ ¬ v 102 ∨ ¬ v 36 ∨ v 26 ∨ ¬ v 21 ∨ v 81 ∨ v 7 ∨ v 1 ∨ v 90 ∨ v 89 ∨ ¬ v 137 ∨ ¬ v 61 ∨ v 4 ∨ ¬ v 3 ∨ v 8 ∨ ¬ v 35 ∨ ¬ v 378 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b334 : ¬ v 334 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b286 : ¬ v 286 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))
  have b476 : v 476 := u5x0 (d14093 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b32 : ¬ v 32 := u4x3 h.g2.c214 (neg2 b6) (neg2 b16) (neg2 b27)
  have b154 : ¬ v 154 := u2x0 h.g9.c821 b32
  have b119 : ¬ v 119 := u2x0 h.g8.c683 b32
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b572 : ¬ v 572 := u3x0 h.g34.c3020 (neg2 b62) b8
  have b20 : v 20 := u5x0 (d14152 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b324 : ¬ v 324 := u2x0 h.g19.c1665 (neg2 b62)
  have b77 : v 77 := u2x0 h.g18.c1655 (neg2 b62)
  have b276 : ¬ v 276 := u2x0 h.g14.c1293 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b272 : ¬ v 272 := u2x0 h.g14.c1269 b88
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b5 : ¬ v 5 := u4x0 (d13879 v h) (neg2 b6) (neg2 b17) (neg2 b69)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b133 : ¬ v 133 := u2x0 h.g8.c720 b91
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b12 : ¬ v 12 := u4x1 h.g2.c240 (neg2 b6) (neg2 b35) (neg2 b38)
  have b22 : ¬ v 22 := u4x1 h.g4.c356 (neg2 b20) (neg2 b36) (neg2 b38)
  have b30 : ¬ v 30 := u4x1 h.g5.c436 (neg2 b27) (neg2 b35) (neg2 b38)
  have b152 : ¬ v 152 := u2x0 h.g9.c815 b30
  have b117 : ¬ v 117 := u2x0 h.g7.c677 b30
  have b58 : v 58 := u6x0 (d9793 v h) (neg2 b74) b119 b117 b25 b118
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b94 : ¬ v 94 := u10x0 (d14167 v h) b152 b154 b334 b286 b26 b90 (neg2 b85) b4 (neg2 b62)
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b98 : ¬ v 98 := u5x0 (d10323 v h) b7 b208 b207 b206
  have b214 : v 214 := u6x5 (d9857 v h) (neg2 b58) (neg2 b57) b7 b213 b212
  have b358 : ¬ v 358 := u3x0 h.g21.c1928 (neg2 b101) b30
  have b310 : ¬ v 310 := u3x0 h.g17.c1556 (neg2 b101) b30
  have b134 : ¬ v 134 := u2x0 h.g8.c723 b98
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b95 : ¬ v 95 := u11x0 (d14169 v h) b325 b277 (neg2 b58) (neg2 b102) b89 (neg2 b137) b324 b276 b33 (neg2 b69)
  have b273 : ¬ v 273 := u2x0 h.g14.c1272 b95
  have b49 : ¬ v 49 := u9x0 (d11920 v h) (neg2 b16) b273 (neg2 b21) b272 (neg2 b3) (neg2 b17) b81 (neg2 b77)
  have b78 : ¬ v 78 := u10x0 (d14170 v h) b310 b358 b22 b12 (neg2 b85) b543 b544 (neg2 b62) (neg2 b93)
  have b153 : v 153 := u6x3 (d9817 v h) b78 (neg2 b74) b154 b152 b26
  have b92 : v 92 := u2x1 h.g9.c816 (neg2 b153)
  have b31 : v 31 := u2x1 h.g9.c818 (neg2 b153)
  have b39 : ¬ v 39 := u4x3 h.g5.c437 (neg2 b27) (neg2 b31) (neg2 b35)
  have b364 : ¬ v 364 := u3x0 h.g22.c1975 (neg2 b102) b39
  have b83 : v 83 := u11x0 (d14171 v h) b364 (neg2 b92) b358 (neg2 b58) b22 b12 b90 b572 (neg2 b62) (neg2 b69)
  have b132 : v 132 := u6x2 (d9805 v h) (neg2 b83) (neg2 b77) b133 b49 b134
  have b54 : v 54 := u2x1 h.g8.c719 (neg2 b132)
  have b51 : ¬ v 51 := u4x2 h.g6.c548 (neg2 b35) (neg2 b38) (neg2 b54)
  have b52 : ¬ v 52 := u4x2 h.g6.c552 (neg2 b36) (neg2 b38) (neg2 b54)
  have b390 : ¬ v 390 := u2x0 h.g23.c2092 b51
  have b422 : ¬ v 422 := u2x0 h.g25.c2218 b51
  have b394 : ¬ v 394 := u2x0 h.g23.c2103 b52
  have b43 : v 43 := u7x5 (d11298 v h) (neg2 b61) (neg2 b15) (neg2 b16) b422 b390 (neg2 b377)
  have b393 : v 393 := u5x2 (d9718 v h) b59 (neg2 b378) b394 b7
  have b44 : ¬ v 44 := u4x3 h.g6.c518 (neg2 b35) (neg2 b36) (neg2 b43)
  exact u2x2 h.g23.c2100 (neg2 b393) b44

theorem d14173 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ v 152 ∨ v 157 ∨ v 154 ∨ v 159 ∨ v 34 ∨ v 26 ∨ ¬ v 27 ∨ ¬ v 35 ∨ ¬ v 62 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inl z))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b153 : v 153 := u6x3 (d9817 v h) b78 (neg2 b74) b154 b152 b26
  have b158 : v 158 := u6x2 (d9820 v h) b78 (neg2 b75) b159 b157 b34
  have b31 : v 31 := u2x1 h.g9.c818 (neg2 b153)
  have b39 : v 39 := u2x1 h.g9.c832 (neg2 b158)
  exact u4x4 h.g5.c437 (neg2 b27) (neg2 b31) (neg2 b35) (neg2 b39)

theorem d14175 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ v 355 ∨ v 307 ∨ v 12 ∨ v 310 ∨ v 358 ∨ ¬ v 85 ∨ v 543 ∨ v 544 ∨ ¬ v 62 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b355 : ¬ v 355 := fun z => rejected (Or.inr (Or.inl z))
  have b307 : ¬ v 307 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b358 : ¬ v 358 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b354 : ¬ v 354 := u2x0 h.g21.c1890 (neg2 b62)
  have b306 : ¬ v 306 := u2x0 h.g17.c1518 (neg2 b62)
  have b305 : ¬ v 305 := u6x3 (d10047 v h) b12 (neg2 b92) b310 b307 b306
  have b353 : ¬ v 353 := u6x4 (d10104 v h) b12 (neg2 b92) b354 b355 b358
  have b546 : v 546 := u5x1 (d10135 v h) b305 b544 b543 (neg2 b85)
  exact u2x2 h.g31.c2735 (neg2 b546) b353

theorem d14176 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ v 361 ∨ v 313 ∨ ¬ v 102 ∨ v 575 ∨ v 90 ∨ v 89 ∨ v 576 ∨ ¬ v 62 ∨ ¬ v 93 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inl z))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b360 : ¬ v 360 := u2x0 h.g22.c1936 (neg2 b62)
  have b312 : ¬ v 312 := u2x0 h.g18.c1564 (neg2 b62)
  have b364 : ¬ v 364 := u3x0 h.g22.c1975 (neg2 b102) b39
  have b316 : ¬ v 316 := u3x0 h.g18.c1603 (neg2 b102) b39
  have b359 : ¬ v 359 := u5x2 (d10105 v h) b90 b364 b361 b360
  have b311 : ¬ v 311 := u5x4 (d10049 v h) b89 b316 b312 b313
  have b578 : ¬ v 578 := u2x0 h.g35.c3073 b359
  exact u5x5 (d10199 v h) b311 b576 b578 b575 (neg2 b93)

theorem d14177 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 101 ∨ v 14 ∨ ¬ v 102 ∨ v 575 ∨ v 90 ∨ v 89 ∨ v 576 ∨ ¬ v 27 ∨ ¬ v 35 ∨ ¬ v 62 ∨ ¬ v 93 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b360 : ¬ v 360 := u2x0 h.g22.c1936 (neg2 b62)
  have b312 : ¬ v 312 := u2x0 h.g18.c1564 (neg2 b62)
  have b313 : ¬ v 313 := u3x0 h.g18.c1578 (neg2 b78) b14
  have b361 : ¬ v 361 := u3x0 h.g22.c1950 (neg2 b78) b14
  have b39 : v 39 := u10x0 (d14176 v h) b361 b313 (neg2 b102) b575 b90 b89 b576 (neg2 b62) (neg2 b93)
  have b31 : ¬ v 31 := u4x1 h.g5.c437 (neg2 b27) (neg2 b35) (neg2 b39)
  have b316 : ¬ v 316 := u3x0 h.g18.c1602 (neg2 b101) b31
  have b364 : ¬ v 364 := u3x0 h.g22.c1974 (neg2 b101) b31
  have b311 : ¬ v 311 := u5x4 (d10049 v h) b89 b316 b312 b313
  have b359 : ¬ v 359 := u5x2 (d10105 v h) b90 b364 b361 b360
  have b578 : v 578 := u5x2 (d10199 v h) b311 b576 b575 (neg2 b93)
  exact u2x2 h.g35.c3073 (neg2 b578) b359

theorem d14178 (v : Nat → Prop) (h : Inputs v) : ¬ v 16 ∨ ¬ v 102 ∨ v 34 ∨ v 26 ∨ v 9 ∨ ¬ v 21 ∨ v 81 ∨ v 575 ∨ v 7 ∨ v 1 ∨ v 90 ∨ v 89 ∨ ¬ v 137 ∨ v 576 ∨ ¬ v 61 ∨ v 4 ∨ ¬ v 3 ∨ v 8 ∨ ¬ v 35 ∨ ¬ v 378 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b476 : v 476 := u5x0 (d14093 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b5 : ¬ v 5 := u4x0 (d13879 v h) (neg2 b6) (neg2 b17) (neg2 b69)
  have b373 : ¬ v 373 := u3x0 h.g23.c2050 (neg2 b61) b5
  have b540 : ¬ v 540 := u3x0 h.g31.c2681 (neg2 b61) b5
  have b63 : v 63 := u7x0 (d13534 v h) b33 b9 b540 b373 b1 (neg2 b84)
  have b508 : v 508 := u10x2 (d13573 v h) b411 (neg2 b63) b8 b10 (neg2 b62) b543 b507 b4 (neg2 b85)
  have b36 : v 36 := u3x2 h.g29.c2556 (neg2 b508) (neg2 b62)
  have b29 : v 29 := u3x2 h.g27.c2430 (neg2 b476) (neg2 b63)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b572 : ¬ v 572 := u3x0 h.g34.c3020 (neg2 b62) b8
  have b324 : ¬ v 324 := u2x0 h.g19.c1665 (neg2 b62)
  have b77 : v 77 := u2x0 h.g18.c1655 (neg2 b62)
  have b276 : ¬ v 276 := u2x0 h.g14.c1293 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b272 : ¬ v 272 := u2x0 h.g14.c1269 b88
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b133 : ¬ v 133 := u2x0 h.g8.c720 b91
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b32 : ¬ v 32 := u4x3 h.g2.c214 (neg2 b6) (neg2 b16) (neg2 b27)
  have b154 : ¬ v 154 := u2x0 h.g9.c821 b32
  have b38 : ¬ v 38 := u24x0 (d14172 v h) (neg2 b16) b334 b286 (neg2 b102) (neg2 b36) b26 (neg2 b21) b81 b7 b1 b90 b89 (neg2 b137) (neg2 b61) b4 (neg2 b3) b8 (neg2 b35) (neg2 b378) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  have b157 : ¬ v 157 := u2x0 h.g9.c829 b38
  have b358 : ¬ v 358 := u3x0 h.g22.c1929 (neg2 b102) b38
  have b58 : v 58 := u6x0 (d9796 v h) (neg2 b75) b124 b33 b123 b122
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b95 : ¬ v 95 := u11x0 (d14169 v h) b325 b277 (neg2 b58) (neg2 b102) b89 (neg2 b137) b324 b276 b33 (neg2 b69)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b273 : ¬ v 273 := u2x0 h.g14.c1272 b95
  have b98 : ¬ v 98 := u5x0 (d10004 v h) b9 b243 b242 b241
  have b249 : v 249 := u6x3 (d9880 v h) b81 (neg2 b57) b248 b9 b247
  have b49 : ¬ v 49 := u9x0 (d11920 v h) (neg2 b16) b273 (neg2 b21) b272 (neg2 b3) (neg2 b17) b81 (neg2 b77)
  have b134 : ¬ v 134 := u2x0 h.g8.c723 b98
  have b15 : v 15 := u2x1 h.g13.c1207 (neg2 b249)
  have b14 : ¬ v 14 := u11x0 (d14168 v h) (neg2 b15) (neg2 b58) (neg2 b16) (neg2 b102) b575 b576 (neg2 b61) (neg2 b35) (neg2 b6) (neg2 b69)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b219 : v 219 := u6x3 (d9860 v h) b80 (neg2 b72) b218 b8 b217
  have b101 : v 101 := u2x1 h.g12.c1081 (neg2 b219)
  have b78 : ¬ v 78 := u12x0 (d14177 v h) (neg2 b101) b14 (neg2 b102) b575 b90 b89 b576 (neg2 b27) (neg2 b35) (neg2 b62) (neg2 b93)
  have b158 : v 158 := u6x2 (d9820 v h) b78 (neg2 b75) b159 b157 b34
  have b152 : v 152 := u10x1 (d14173 v h) b78 b157 b154 b159 b34 b26 (neg2 b27) (neg2 b35) (neg2 b62)
  have b92 : v 92 := u2x1 h.g9.c830 (neg2 b158)
  have b39 : v 39 := u2x1 h.g9.c832 (neg2 b158)
  have b30 : v 30 := u2x1 h.g9.c815 (neg2 b152)
  have b31 : ¬ v 31 := u4x1 h.g5.c437 (neg2 b27) (neg2 b35) (neg2 b39)
  have b22 : ¬ v 22 := u4x1 h.g4.c331 (neg2 b21) (neg2 b29) (neg2 b30)
  have b12 : ¬ v 12 := u4x1 h.g2.c212 (neg2 b6) (neg2 b27) (neg2 b30)
  have b364 : ¬ v 364 := u3x0 h.g22.c1974 (neg2 b101) b31
  have b83 : v 83 := u11x0 (d14171 v h) b364 (neg2 b92) b358 (neg2 b58) b22 b12 b90 b572 (neg2 b62) (neg2 b69)
  have b132 : v 132 := u6x2 (d9805 v h) (neg2 b83) (neg2 b77) b133 b49 b134
  have b54 : v 54 := u2x1 h.g8.c719 (neg2 b132)
  have b53 : ¬ v 53 := u4x2 h.g6.c499 (neg2 b29) (neg2 b30) (neg2 b54)
  have b51 : ¬ v 51 := u4x2 h.g5.c492 (neg2 b27) (neg2 b30) (neg2 b54)
  have b398 : ¬ v 398 := u2x0 h.g24.c2114 b53
  have b390 : ¬ v 390 := u2x0 h.g23.c2092 b51
  have b422 : ¬ v 422 := u2x0 h.g25.c2218 b51
  have b397 : v 397 := u5x3 (d9720 v h) b59 (neg2 b379) b9 b398
  have b43 : v 43 := u7x5 (d11298 v h) (neg2 b61) (neg2 b15) (neg2 b16) b422 b390 (neg2 b377)
  have b45 : v 45 := u2x1 h.g24.c2111 (neg2 b397)
  exact u4x4 h.g5.c463 (neg2 b27) (neg2 b29) (neg2 b43) (neg2 b45)

theorem d14179 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ v 26 ∨ v 9 ∨ ¬ v 21 ∨ v 81 ∨ v 575 ∨ v 7 ∨ v 1 ∨ v 612 ∨ ¬ v 382 ∨ ¬ v 137 ∨ v 576 ∨ ¬ v 61 ∨ ¬ v 3 ∨ v 8 ∨ ¬ v 35 ∨ ¬ v 378 ∨ v 321 ∨ ¬ v 18 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b321 : ¬ v 321 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))
  have b20 : v 20 := u5x0 (d14152 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b476 : v 476 := u5x0 (d14093 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b5 : ¬ v 5 := u4x0 (d13879 v h) (neg2 b6) (neg2 b17) (neg2 b69)
  have b373 : ¬ v 373 := u3x0 h.g23.c2050 (neg2 b61) b5
  have b540 : ¬ v 540 := u3x0 h.g31.c2681 (neg2 b61) b5
  have b63 : v 63 := u7x0 (d13534 v h) b33 b9 b540 b373 b1 (neg2 b84)
  have b508 : v 508 := u10x2 (d13573 v h) b411 (neg2 b63) b8 b10 (neg2 b62) b543 b507 b4 (neg2 b85)
  have b36 : v 36 := u3x2 h.g29.c2556 (neg2 b508) (neg2 b62)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b90 : ¬ v 90 := u5x0 (d11611 v h) (neg2 b69) (neg2 b137) (neg2 b17) (neg2 b18)
  have b89 : ¬ v 89 := u5x0 (d11592 v h) (neg2 b137) (neg2 b69) (neg2 b18) (neg2 b17)
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b318 : ¬ v 318 := u2x0 h.g18.c1610 (neg2 b62)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b16 : ¬ v 16 := u24x0 (d14178 v h) (neg2 b102) b34 b26 b9 (neg2 b21) b81 b575 b7 b1 b90 b89 (neg2 b137) b576 (neg2 b61) b4 (neg2 b3) b8 (neg2 b35) (neg2 b378) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b317 : ¬ v 317 := u11x0 (d12671 v h) b321 b543 b373 b16 b544 (neg2 b17) (neg2 b137) (neg2 b18) b318 (neg2 b69)
  have b614 : v 614 := u4x1 (d10271 v h) b317 b612 (neg2 b102)
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b442 : ¬ v 442 := u2x0 h.g26.c2272 (neg2 b365)
  have b546 : ¬ v 546 := u3x0 h.g31.c2742 (neg2 b365) b16
  have b441 : v 441 := u5x4 (d9924 v h) b60 (neg2 b382) b442 b16
  have b281 : ¬ v 281 := u6x0 (d10140 v h) b4 b546 b544 b543 (neg2 b85)
  exact u2x2 h.g25.c2268 (neg2 b441) b281

theorem d14180 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ v 280 ∨ v 15 ∨ v 327 ∨ v 279 ∨ v 1 ∨ v 89 ∨ v 620 ∨ ¬ v 137 ∨ v 321 ∨ v 619 ∨ ¬ v 62 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inl z))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b327 : ¬ v 327 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b279 : ¬ v 279 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b620 : ¬ v 620 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b321 : ¬ v 321 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b619 : ¬ v 619 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b324 : ¬ v 324 := u2x0 h.g19.c1665 (neg2 b62)
  have b318 : ¬ v 318 := u2x0 h.g18.c1610 (neg2 b62)
  have b276 : ¬ v 276 := u2x0 h.g14.c1293 (neg2 b62)
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b319 : ¬ v 319 := u3x0 h.g18.c1623 (neg2 b58) b15
  have b275 : ¬ v 275 := u6x5 (d10007 v h) b89 b280 b277 b276 b279
  have b317 : ¬ v 317 := u5x1 (d10056 v h) b89 b318 b319 b321
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b104 : ¬ v 104 := u4x1 (d10287 v h) b317 b620 b619
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b328 : ¬ v 328 := u2x0 h.g19.c1698 b104
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  exact u7x7 (d12103 v h) (neg2 b323) (neg2 b137) b327 (neg2 b69) b328 b324 b325

theorem d14181 (v : Nat → Prop) (h : Inputs v) : ¬ v 16 ∨ v 615 ∨ v 327 ∨ v 279 ∨ ¬ v 14 ∨ ¬ v 13 ∨ v 59 ∨ v 1 ∨ v 89 ∨ v 25 ∨ v 620 ∨ v 616 ∨ ¬ v 382 ∨ ¬ v 137 ∨ v 540 ∨ ¬ v 27 ∨ ¬ v 35 ∨ v 321 ∨ v 619 ∨ ¬ v 62 ∨ v 33 ∨ v 123 ∨ v 118 ∨ ¬ v 6 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b615 : ¬ v 615 := fun z => rejected (Or.inr (Or.inl z))
  have b327 : ¬ v 327 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b279 : ¬ v 279 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b620 : ¬ v 620 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b616 : ¬ v 616 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b321 : ¬ v 321 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b619 : ¬ v 619 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))))
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b40 : ¬ v 40 := u4x3 h.g2.c242 (neg2 b6) (neg2 b16) (neg2 b35)
  have b32 : ¬ v 32 := u4x3 h.g2.c214 (neg2 b6) (neg2 b16) (neg2 b27)
  have b15 : ¬ v 15 := u4x1 h.g0.c28 (neg2 b13) (neg2 b14) (neg2 b16)
  have b124 : ¬ v 124 := u2x0 h.g8.c697 b40
  have b119 : ¬ v 119 := u2x0 h.g8.c683 b32
  have b365 : ¬ v 365 := u7x0 (d12670 v h) b540 (neg2 b382) b15 b59 b1 (neg2 b84)
  have b103 : ¬ v 103 := u4x1 (d10279 v h) b365 b615 b616
  have b280 : ¬ v 280 := u2x0 h.g15.c1326 b103
  have b58 : ¬ v 58 := u13x0 (d14180 v h) b280 b15 b327 b279 b1 b89 b620 (neg2 b137) b321 b619 (neg2 b62) (neg2 b69)
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b117 : v 117 := u6x3 (d9793 v h) b58 (neg2 b74) b119 b25 b118
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b30 : v 30 := u2x1 h.g7.c677 (neg2 b117)
  exact u4x4 h.g5.c436 (neg2 b27) (neg2 b30) (neg2 b35) (neg2 b38)

theorem d14182 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ v 328 ∨ v 327 ∨ ¬ v 29 ∨ v 9 ∨ v 59 ∨ v 1 ∨ ¬ v 137 ∨ ¬ v 27 ∨ ¬ v 61 ∨ v 324 ∨ v 5 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inl z))
  have b327 : ¬ v 327 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b324 : ¬ v 324 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b323 : ¬ v 323 := u7x0 (d12103 v h) (neg2 b137) b327 (neg2 b69) b328 b324 b325
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b389 : v 389 := u5x4 (d9717 v h) (neg2 b61) (neg2 b377) b390 b5
  have b397 : v 397 := u5x3 (d9720 v h) b59 (neg2 b379) b9 b398
  have b43 : v 43 := u2x1 h.g23.c2089 (neg2 b389)
  have b45 : v 45 := u2x1 h.g24.c2111 (neg2 b397)
  exact u4x4 h.g5.c463 (neg2 b27) (neg2 b29) (neg2 b43) (neg2 b45)

theorem d14183 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ v 58 ∨ v 317 ∨ v 16 ∨ ¬ v 36 ∨ v 595 ∨ v 575 ∨ ¬ v 85 ∨ v 25 ∨ v 596 ∨ v 576 ∨ ¬ v 27 ∨ v 543 ∨ v 544 ∨ ¬ v 35 ∨ v 24 ∨ ¬ v 20 ∨ ¬ v 74 ∨ v 118 ∨ ¬ v 93 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inl z))
  have b317 : ¬ v 317 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b595 : ¬ v 595 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b596 : ¬ v 596 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b22 : ¬ v 22 := u4x1 h.g4.c356 (neg2 b20) (neg2 b36) (neg2 b38)
  have b30 : ¬ v 30 := u4x1 h.g5.c436 (neg2 b27) (neg2 b35) (neg2 b38)
  have b117 : ¬ v 117 := u2x0 h.g7.c677 b30
  have b119 : v 119 := u6x2 (d9793 v h) b58 (neg2 b74) b117 b25 b118
  have b98 : v 98 := u2x1 h.g8.c681 (neg2 b119)
  have b598 : v 598 := u5x4 (d10239 v h) b317 (neg2 b98) b595 b596
  have b365 : v 365 := u2x1 h.g37.c3288 (neg2 b598)
  have b546 : ¬ v 546 := u3x0 h.g31.c2742 (neg2 b365) b16
  have b578 : ¬ v 578 := u3x0 h.g35.c3080 (neg2 b365) b24
  have b305 : v 305 := u5x0 (d10135 v h) b546 b544 b543 (neg2 b85)
  exact u6x6 (d10202 v h) b22 (neg2 b305) b576 b578 b575 (neg2 b93)

theorem d14184 (v : Nat → Prop) (h : Inputs v) : v 81 ∨ v 576 ∨ ¬ v 444 ∨ ¬ v 3 ∨ v 8 ∨ ¬ v 378 ∨ v 24 ∨ ¬ v 18 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : ¬ v 81 := fun z => rejected (Or.inl z)
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b138 : ¬ v 138 := u4x1 (d13658 v h) (neg2 b444) b411 b60
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b595 : ¬ v 595 := u2x0 (d8413 v h) b1
  have b476 : v 476 := u5x0 (d14093 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b66 : ¬ v 66 := u3x1 h.g26.c2307 (neg2 b444) b24
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b575 : ¬ v 575 := u3x0 h.g35.c3055 (neg2 b382) b24
  have b20 : v 20 := u5x0 (d14152 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b89 : ¬ v 89 := u5x0 (d11592 v h) (neg2 b137) (neg2 b69) (neg2 b18) (neg2 b17)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b620 : ¬ v 620 := u2x0 h.g39.c3518 b66
  have b616 : ¬ v 616 := u2x0 h.g39.c3476 b66
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b5 : ¬ v 5 := u4x0 (d13879 v h) (neg2 b6) (neg2 b17) (neg2 b69)
  have b596 : ¬ v 596 := u3x0 h.g37.c3275 (neg2 b61) b5
  have b540 : ¬ v 540 := u3x0 h.g31.c2681 (neg2 b61) b5
  have b373 : ¬ v 373 := u3x0 h.g23.c2050 (neg2 b61) b5
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b35 : v 35 := u8x0 (d14166 v h) (neg2 b378) b24 (neg2 b18) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b321 : ¬ v 321 := u3x0 h.g18.c1639 (neg2 b93) b24
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b619 : ¬ v 619 := u4x0 (d11461 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b324 : ¬ v 324 := u2x0 h.g19.c1665 (neg2 b62)
  have b318 : ¬ v 318 := u2x0 h.g18.c1610 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b76 : v 76 := u2x0 h.g14.c1283 (neg2 b62)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b267 : ¬ v 267 := u2x0 h.g14.c1255 b88
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b21 : v 21 := u6x3 (d9888 v h) b81 (neg2 b73) b259 b257 b258
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b63 : v 63 := u7x0 (d13534 v h) b33 b9 b540 b373 b1 (neg2 b84)
  have b29 : v 29 := u3x2 h.g27.c2430 (neg2 b476) (neg2 b63)
  have b26 : ¬ v 26 := u5x2 (d12489 v h) (neg2 b63) (neg2 b444) (neg2 b476) (neg2 b18)
  have b508 : v 508 := u10x2 (d13573 v h) b411 (neg2 b63) b8 b10 (neg2 b62) b543 b507 b4 (neg2 b85)
  have b36 : v 36 := u3x2 h.g29.c2556 (neg2 b508) (neg2 b62)
  have b102 : ¬ v 102 := u23x0 (d14179 v h) b26 b9 (neg2 b21) b81 b575 b7 b1 b612 (neg2 b382) (neg2 b137) b576 (neg2 b61) (neg2 b3) b8 (neg2 b35) (neg2 b378) b321 (neg2 b18) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b249 : ¬ v 249 := u2x0 h.g13.c1205 b102
  have b254 : ¬ v 254 := u2x0 h.g14.c1219 b102
  have b269 : ¬ v 269 := u2x0 h.g14.c1261 b102
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b248 : v 248 := u6x2 (d9880 v h) b81 (neg2 b57) b249 b9 b247
  have b253 : v 253 := u6x5 (d9884 v h) b81 (neg2 b72) b254 b10 b252
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b13 : v 13 := u2x1 h.g13.c1204 (neg2 b248)
  have b14 : v 14 := u2x1 h.g14.c1218 (neg2 b253)
  have b279 : ¬ v 279 := u3x0 h.g15.c1324 (neg2 b95) b33
  have b327 : ¬ v 327 := u3x0 h.g19.c1696 (neg2 b95) b33
  have b42 : ¬ v 42 := u9x0 (d13435 v h) (neg2 b13) (neg2 b18) b81 (neg2 b21) b267 (neg2 b2) b269 (neg2 b76)
  have b615 : ¬ v 615 := u3x0 h.g39.c3470 (neg2 b376) b42
  have b16 : ¬ v 16 := u25x0 (d14181 v h) b615 b327 b279 (neg2 b14) (neg2 b13) b59 b1 b89 b25 b620 b616 (neg2 b382) (neg2 b137) b540 (neg2 b27) (neg2 b35) b321 b619 (neg2 b62) b33 b123 b118 (neg2 b6) (neg2 b69)
  have b317 : ¬ v 317 := u11x0 (d12671 v h) b321 b543 b373 b16 b544 (neg2 b17) (neg2 b137) (neg2 b18) b318 (neg2 b69)
  have b104 : ¬ v 104 := u4x1 (d10287 v h) b317 b620 b619
  have b328 : ¬ v 328 := u2x0 h.g19.c1698 b104
  have b58 : ¬ v 58 := u13x0 (d14182 v h) b328 b327 (neg2 b29) b9 b59 b1 (neg2 b137) (neg2 b27) (neg2 b61) b324 b5 (neg2 b69)
  have b38 : ¬ v 38 := u20x0 (d14183 v h) b58 b317 b16 (neg2 b36) b595 b575 (neg2 b85) b25 b596 b576 (neg2 b27) b543 b544 (neg2 b35) b24 (neg2 b20) (neg2 b74) b118 (neg2 b93)
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  have b124 : v 124 := u6x2 (d9796 v h) b58 (neg2 b75) b33 b123 b122
  have b98 : v 98 := u2x1 h.g8.c695 (neg2 b124)
  have b598 : v 598 := u5x4 (d10239 v h) b317 (neg2 b98) b595 b596
  have b365 : v 365 := u2x1 h.g37.c3288 (neg2 b598)
  have b442 : ¬ v 442 := u2x0 h.g26.c2272 (neg2 b365)
  have b546 : ¬ v 546 := u3x0 h.g31.c2742 (neg2 b365) b16
  have b441 : v 441 := u5x4 (d9924 v h) b60 (neg2 b382) b442 b16
  have b281 : ¬ v 281 := u6x0 (d10140 v h) b4 b546 b544 b543 (neg2 b85)
  exact u2x2 h.g25.c2268 (neg2 b441) b281

theorem d14185 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ ¬ v 102 ∨ ¬ v 81 ∨ v 90 ∨ v 89 ∨ v 612 ∨ v 369 ∨ v 321 ∨ ¬ v 62 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b369 : ¬ v 369 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b321 : ¬ v 321 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b366 : ¬ v 366 := u2x0 h.g22.c1982 (neg2 b62)
  have b318 : ¬ v 318 := u2x0 h.g18.c1610 (neg2 b62)
  have b367 : ¬ v 367 := u3x0 h.g22.c1999 (neg2 b81) b40
  have b319 : ¬ v 319 := u3x0 h.g18.c1627 (neg2 b81) b40
  have b365 : ¬ v 365 := u5x1 (d10112 v h) b90 b367 b366 b369
  have b317 : ¬ v 317 := u5x1 (d10056 v h) b89 b318 b319 b321
  have b614 : ¬ v 614 := u2x0 h.g39.c3452 b365
  exact u4x4 (d10271 v h) b317 b614 b612 (neg2 b102)

theorem d14186 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ ¬ v 3 ∨ v 19 ∨ v 8 ∨ ¬ v 378 ∨ v 24 ∨ ¬ v 18 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b35 : v 35 := u8x0 (d14166 v h) (neg2 b378) b24 (neg2 b18) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b369 : ¬ v 369 := u3x0 h.g22.c2011 (neg2 b93) b24
  have b321 : ¬ v 321 := u3x0 h.g18.c1639 (neg2 b93) b24
  have b476 : v 476 := u5x0 (d14093 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b5 : ¬ v 5 := u4x0 (d13879 v h) (neg2 b6) (neg2 b17) (neg2 b69)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b138 : ¬ v 138 := u4x1 (d13658 v h) (neg2 b444) b411 b60
  have b66 : ¬ v 66 := u3x1 h.g26.c2307 (neg2 b444) b24
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b373 : ¬ v 373 := u3x0 h.g23.c2050 (neg2 b61) b5
  have b540 : ¬ v 540 := u3x0 h.g31.c2681 (neg2 b61) b5
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b89 : ¬ v 89 := u5x0 (d11592 v h) (neg2 b137) (neg2 b69) (neg2 b18) (neg2 b17)
  have b90 : ¬ v 90 := u5x0 (d11611 v h) (neg2 b69) (neg2 b137) (neg2 b17) (neg2 b18)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b81 : v 81 := u12x0 (d14184 v h) b576 (neg2 b444) (neg2 b3) b8 (neg2 b378) b24 (neg2 b18) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b508 : ¬ v 508 := u2x0 h.g29.c2552 (neg2 b81)
  have b379 : v 379 := u2x0 h.g29.c2532 (neg2 b81)
  have b9 : v 9 := u8x1 (d12961 v h) b33 (neg2 b379) b508 b540 b373 b1 (neg2 b84)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b178 : v 178 := u6x5 (d9832 v h) b79 (neg2 b57) b179 b177 b5
  have b122 : v 122 := u6x5 (d9797 v h) (neg2 b81) (neg2 b75) b124 b33 b123
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b30 : ¬ v 30 := u4x1 h.g5.c436 (neg2 b27) (neg2 b35) (neg2 b38)
  have b117 : ¬ v 117 := u2x0 h.g7.c677 b30
  have b40 : v 40 := u9x0 (d14185 v h) (neg2 b102) (neg2 b81) b90 b89 b612 b369 b321 (neg2 b62)
  have b16 : ¬ v 16 := u4x1 h.g2.c242 (neg2 b6) (neg2 b35) (neg2 b40)
  have b32 : ¬ v 32 := u4x1 h.g5.c438 (neg2 b27) (neg2 b35) (neg2 b40)
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b119 : ¬ v 119 := u2x0 h.g8.c683 b32
  have b218 : v 218 := u6x2 (d9860 v h) b80 (neg2 b72) b219 b8 b217
  have b58 : v 58 := u6x0 (d9793 v h) (neg2 b74) b119 b117 b25 b118
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b94 : v 94 := u2x1 h.g12.c1078 (neg2 b218)
  have b15 : v 15 := u8x0 (d9301 v h) b32 (neg2 b94) (neg2 b61) (neg2 b58) (neg2 b84) (neg2 b102) b612
  have b34 : v 34 := u13x5 (d13907 v h) b63 (neg2 b85) (neg2 b14) b1 (neg2 b13) (neg2 b62) b4 (neg2 b18) b8 b33 (neg2 b17) (neg2 b69)
  exact u4x4 h.g1.c97 (neg2 b2) (neg2 b15) (neg2 b34) (neg2 b40)

theorem d14188 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ ¬ v 38 ∨ v 59 ∨ ¬ v 377 ∨ v 7 ∨ ¬ v 36 ∨ ¬ v 35 ∨ ¬ v 378 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b51 : ¬ v 51 := u4x2 h.g6.c548 (neg2 b35) (neg2 b38) (neg2 b54)
  have b52 : ¬ v 52 := u4x2 h.g6.c552 (neg2 b36) (neg2 b38) (neg2 b54)
  have b390 : ¬ v 390 := u2x0 h.g23.c2092 b51
  have b394 : ¬ v 394 := u2x0 h.g23.c2103 b52
  have b389 : v 389 := u5x4 (d9716 v h) b59 (neg2 b377) b390 b5
  have b393 : v 393 := u5x2 (d9718 v h) b59 (neg2 b378) b394 b7
  have b43 : v 43 := u2x1 h.g23.c2089 (neg2 b389)
  have b44 : v 44 := u2x1 h.g23.c2100 (neg2 b393)
  exact u4x4 h.g6.c518 (neg2 b35) (neg2 b36) (neg2 b43) (neg2 b44)

theorem d14189 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ v 608 ∨ v 59 ∨ v 26 ∨ v 49 ∨ ¬ v 58 ∨ v 134 ∨ v 7 ∨ v 90 ∨ ¬ v 101 ∨ ¬ v 36 ∨ ¬ v 35 ∨ ¬ v 378 ∨ v 369 ∨ ¬ v 62 ∨ v 133 ∨ v 5 ∨ ¬ v 6 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b134 : ¬ v 134 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b369 : ¬ v 369 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b133 : ¬ v 133 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b366 : ¬ v 366 := u2x0 h.g22.c1982 (neg2 b62)
  have b77 : v 77 := u2x0 h.g18.c1655 (neg2 b62)
  have b12 : ¬ v 12 := u4x1 h.g2.c240 (neg2 b6) (neg2 b35) (neg2 b38)
  have b54 : ¬ v 54 := u9x0 (d14188 v h) (neg2 b38) b59 (neg2 b377) b7 (neg2 b36) (neg2 b35) (neg2 b378) b5
  have b434 : ¬ v 434 := u2x0 h.g25.c2251 b54
  have b132 : ¬ v 132 := u2x0 h.g8.c719 b54
  have b433 : v 433 := u5x4 (d9916 v h) b60 (neg2 b380) b12 b434
  have b83 : ¬ v 83 := u6x0 (d9805 v h) (neg2 b77) b132 b133 b49 b134
  have b281 : v 281 := u2x1 h.g25.c2246 (neg2 b433)
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b610 : v 610 := u6x2 (d10269 v h) (neg2 b281) b26 b608 (neg2 b101) b607
  have b365 : ¬ v 365 := u5x1 (d10112 v h) b90 b367 b366 b369
  exact u2x2 h.g38.c3411 (neg2 b610) b365

theorem d14190 (v : Nat → Prop) (h : Inputs v) : v 576 ∨ ¬ v 78 ∨ ¬ v 27 ∨ ¬ v 15 ∨ ¬ v 58 ∨ ¬ v 16 ∨ v 90 ∨ v 89 ∨ ¬ v 102 ∨ ¬ v 101 ∨ ¬ v 35 ∨ ¬ v 62 ∨ ¬ v 6 ∨ ¬ v 93 := by
  apply Classical.byContradiction
  intro rejected
  have b576 : ¬ v 576 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b14 : v 14 := u12x2 (d14177 v h) (neg2 b78) (neg2 b101) (neg2 b102) b575 b90 b89 b576 (neg2 b27) (neg2 b35) (neg2 b62) (neg2 b93)
  have b39 : ¬ v 39 := u4x3 h.g2.c241 (neg2 b6) (neg2 b14) (neg2 b35)
  have b13 : ¬ v 13 := u4x0 h.g0.c28 (neg2 b15) (neg2 b14) (neg2 b16)
  have b313 : ¬ v 313 := u3x0 h.g18.c1577 (neg2 b58) b13
  have b361 : ¬ v 361 := u3x0 h.g22.c1949 (neg2 b58) b13
  exact u10x10 (d14176 v h) b39 b361 b313 (neg2 b102) b575 b90 b89 b576 (neg2 b62) (neg2 b93)

theorem d14191 (v : Nat → Prop) (h : Inputs v) : ¬ v 65 ∨ ¬ v 27 ∨ ¬ v 508 ∨ ¬ v 35 ∨ ¬ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b31 : v 31 := u3x2 h.g28.c2432 (neg2 b476) (neg2 b65)
  have b39 : v 39 := u3x2 h.g29.c2558 (neg2 b508) (neg2 b65)
  exact u4x4 h.g5.c437 (neg2 b27) (neg2 b31) (neg2 b35) (neg2 b39)

theorem d14192 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ v 358 ∨ v 157 ∨ ¬ v 15 ∨ v 59 ∨ ¬ v 508 ∨ v 26 ∨ v 9 ∨ v 49 ∨ ¬ v 21 ∨ ¬ v 58 ∨ ¬ v 16 ∨ v 134 ∨ v 90 ∨ v 89 ∨ v 159 ∨ ¬ v 29 ∨ ¬ v 102 ∨ v 34 ∨ ¬ v 101 ∨ v 572 ∨ ¬ v 35 ∨ ¬ v 476 ∨ v 5 ∨ ¬ v 6 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b358 : ¬ v 358 := fun z => rejected (Or.inr (Or.inl z))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b134 : ¬ v 134 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b572 : ¬ v 572 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))))
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b77 : v 77 := u2x0 h.g18.c1655 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b133 : ¬ v 133 := u2x0 h.g8.c720 b91
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b65 : ¬ v 65 := u5x0 (d14191 v h) (neg2 b27) (neg2 b508) (neg2 b35) (neg2 b476)
  have b576 : ¬ v 576 := u2x0 h.g35.c3056 b65
  have b78 : ¬ v 78 := u14x1 (d14190 v h) b576 (neg2 b27) (neg2 b15) (neg2 b58) (neg2 b16) b90 b89 (neg2 b102) (neg2 b101) (neg2 b35) (neg2 b62) (neg2 b6) (neg2 b93)
  have b152 : v 152 := u10x1 (d14173 v h) b78 b157 b154 b159 b34 b26 (neg2 b27) (neg2 b35) (neg2 b62)
  have b158 : v 158 := u6x2 (d9820 v h) b78 (neg2 b75) b159 b157 b34
  have b30 : v 30 := u2x1 h.g9.c815 (neg2 b152)
  have b92 : v 92 := u2x1 h.g9.c830 (neg2 b158)
  have b39 : v 39 := u2x1 h.g9.c832 (neg2 b158)
  have b22 : ¬ v 22 := u4x1 h.g4.c331 (neg2 b21) (neg2 b29) (neg2 b30)
  have b12 : ¬ v 12 := u4x1 h.g2.c212 (neg2 b6) (neg2 b27) (neg2 b30)
  have b31 : ¬ v 31 := u4x1 h.g5.c437 (neg2 b27) (neg2 b35) (neg2 b39)
  have b364 : ¬ v 364 := u3x0 h.g22.c1974 (neg2 b101) b31
  have b83 : v 83 := u11x0 (d14171 v h) b364 (neg2 b92) b358 (neg2 b58) b22 b12 b90 b572 (neg2 b62) (neg2 b69)
  have b132 : v 132 := u6x2 (d9805 v h) (neg2 b83) (neg2 b77) b133 b49 b134
  have b54 : v 54 := u2x1 h.g8.c719 (neg2 b132)
  have b53 : ¬ v 53 := u4x2 h.g6.c499 (neg2 b29) (neg2 b30) (neg2 b54)
  have b51 : ¬ v 51 := u4x2 h.g5.c492 (neg2 b27) (neg2 b30) (neg2 b54)
  have b398 : ¬ v 398 := u2x0 h.g24.c2114 b53
  have b390 : ¬ v 390 := u2x0 h.g23.c2092 b51
  have b397 : v 397 := u5x3 (d9720 v h) b59 (neg2 b379) b9 b398
  have b389 : v 389 := u5x4 (d9716 v h) b59 (neg2 b377) b390 b5
  have b45 : v 45 := u2x1 h.g24.c2111 (neg2 b397)
  have b43 : v 43 := u2x1 h.g23.c2089 (neg2 b389)
  exact u4x4 h.g5.c463 (neg2 b27) (neg2 b29) (neg2 b43) (neg2 b45)

theorem d14193 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 58 ∨ ¬ v 101 ∨ v 444 ∨ v 443 ∨ v 339 ∨ v 291 ∨ ¬ v 62 ∨ v 5 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b287 : ¬ v 287 := u7x6 (d10023 v h) b5 (neg2 b84) b292 b291 b289 b288
  have b335 : ¬ v 335 := u7x4 (d10079 v h) b5 (neg2 b84) b340 b337 b339 b336
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  exact u4x4 (d10342 v h) b335 b445 b443 b444

theorem d14194 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 16 ∨ ¬ v 137 ∨ ¬ v 3 ∨ v 443 ∨ v 19 ∨ v 8 ∨ ¬ v 378 ∨ v 24 ∨ ¬ v 18 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b35 : v 35 := u8x0 (d14166 v h) (neg2 b378) b24 (neg2 b18) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b40 : ¬ v 40 := u4x3 h.g2.c242 (neg2 b6) (neg2 b16) (neg2 b35)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b476 : v 476 := u5x0 (d14093 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b444 : ¬ v 444 := u11x0 (d14186 v h) (neg2 b3) b19 b8 (neg2 b378) b24 (neg2 b18) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b20 : v 20 := u5x0 (d14152 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b2 : v 2 := u3x2 h.g8.c761 (neg2 b137) (neg2 b84)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b98 : ¬ v 98 := u5x0 (d10323 v h) b7 b208 b207 b206
  have b134 : ¬ v 134 := u2x0 h.g8.c723 b98
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b90 : ¬ v 90 := u5x0 (d11611 v h) (neg2 b69) (neg2 b137) (neg2 b17) (neg2 b18)
  have b89 : ¬ v 89 := u5x0 (d11592 v h) (neg2 b137) (neg2 b69) (neg2 b18) (neg2 b17)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b159 : ¬ v 159 := u2x0 h.g9.c833 b99
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b572 : ¬ v 572 := u3x0 h.g34.c3020 (neg2 b62) b8
  have b369 : ¬ v 369 := u3x0 h.g22.c2011 (neg2 b93) b24
  have b321 : ¬ v 321 := u3x0 h.g18.c1639 (neg2 b93) b24
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b324 : ¬ v 324 := u2x0 h.g19.c1665 (neg2 b62)
  have b77 : v 77 := u2x0 h.g18.c1655 (neg2 b62)
  have b276 : ¬ v 276 := u2x0 h.g14.c1293 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b272 : ¬ v 272 := u2x0 h.g14.c1269 b88
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b5 : ¬ v 5 := u4x0 (d13879 v h) (neg2 b6) (neg2 b17) (neg2 b69)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b133 : ¬ v 133 := u2x0 h.g8.c720 b91
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b95 : ¬ v 95 := u11x0 (d14169 v h) b325 b277 (neg2 b58) (neg2 b102) b89 (neg2 b137) b324 b276 b33 (neg2 b69)
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b273 : ¬ v 273 := u2x0 h.g14.c1272 b95
  have b27 : v 27 := u10x0 (d14193 v h) (neg2 b58) (neg2 b101) b444 b443 b339 b291 (neg2 b62) b5 (neg2 b84)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b28 : ¬ v 28 := u4x1 h.g5.c434 (neg2 b27) (neg2 b35) (neg2 b36)
  have b10 : ¬ v 10 := u4x1 h.g2.c211 (neg2 b6) (neg2 b27) (neg2 b29)
  have b32 : ¬ v 32 := u4x3 h.g2.c214 (neg2 b6) (neg2 b16) (neg2 b27)
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b608 : ¬ v 608 := u3x0 h.g38.c3399 (neg2 b62) b28
  have b299 : ¬ v 299 := u7x4 (d11693 v h) (neg2 b62) (neg2 b379) b10 b8 b4 (neg2 b85)
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b508 : v 508 := u12x4 (d12964 v h) (neg2 b378) b507 b509 b612 b34 b8 (neg2 b62) b544 b4 (neg2 b85) (neg2 b102)
  have b81 : ¬ v 81 := u9x2 (d14185 v h) b40 (neg2 b102) b90 b89 b612 b369 b321 (neg2 b62)
  have b21 : v 21 := u6x3 (d9888 v h) b81 (neg2 b73) b259 b257 b258
  have b49 : ¬ v 49 := u9x0 (d11920 v h) (neg2 b16) b273 (neg2 b21) b272 (neg2 b3) (neg2 b17) b81 (neg2 b77)
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b249 : v 249 := u6x3 (d9880 v h) b81 (neg2 b57) b248 b9 b247
  have b38 : ¬ v 38 := u19x0 (d14189 v h) b608 b59 b26 b49 (neg2 b58) b134 b7 b90 (neg2 b101) (neg2 b36) (neg2 b35) (neg2 b378) b369 (neg2 b62) b133 b5 (neg2 b6) b60
  have b15 : v 15 := u2x1 h.g13.c1207 (neg2 b249)
  have b157 : ¬ v 157 := u2x0 h.g9.c829 b38
  have b358 : ¬ v 358 := u3x0 h.g22.c1929 (neg2 b102) b38
  exact u26x26 (d14192 v h) (neg2 b27) b358 b157 (neg2 b15) b59 (neg2 b508) b26 b9 b49 (neg2 b21) (neg2 b58) (neg2 b16) b134 b90 b89 b159 (neg2 b29) (neg2 b102) b34 (neg2 b101) b572 (neg2 b35) (neg2 b476) b5 (neg2 b6) (neg2 b69)

theorem d14195 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ v 58 ∨ ¬ v 16 ∨ v 134 ∨ ¬ v 137 ∨ ¬ v 29 ∨ v 119 ∨ ¬ v 102 ∨ ¬ v 36 ∨ ¬ v 3 ∨ v 8 ∨ ¬ v 378 ∨ v 24 ∨ ¬ v 18 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inl z))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b134 : ¬ v 134 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b5 : ¬ v 5 := u4x0 (d13879 v h) (neg2 b6) (neg2 b17) (neg2 b69)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b476 : v 476 := u5x0 (d14093 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b35 : v 35 := u8x0 (d14166 v h) (neg2 b378) b24 (neg2 b18) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b40 : ¬ v 40 := u4x3 h.g2.c242 (neg2 b6) (neg2 b16) (neg2 b35)
  have b87 : ¬ v 87 := u5x0 (d6976 v h) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b18)
  have b237 : ¬ v 237 := u2x0 h.g13.c1131 b87
  have b20 : v 20 := u5x0 (d14152 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b2 : v 2 := u3x2 h.g8.c761 (neg2 b137) (neg2 b84)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b90 : ¬ v 90 := u5x0 (d11611 v h) (neg2 b69) (neg2 b137) (neg2 b17) (neg2 b18)
  have b89 : ¬ v 89 := u5x0 (d11592 v h) (neg2 b137) (neg2 b69) (neg2 b18) (neg2 b17)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b369 : ¬ v 369 := u3x0 h.g22.c2011 (neg2 b93) b24
  have b321 : ¬ v 321 := u3x0 h.g18.c1639 (neg2 b93) b24
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b539 : ¬ v 539 := u4x0 (d11399 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b77 : v 77 := u2x0 h.g18.c1655 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b133 : ¬ v 133 := u2x0 h.g8.c720 b91
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b612 : ¬ v 612 := u11x3 (d11598 v h) (neg2 b62) b9 (neg2 b21) b7 (neg2 b20) b1 (neg2 b84) b507 b539 (neg2 b17)
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b117 : v 117 := u6x3 (d9793 v h) b58 (neg2 b74) b119 b25 b118
  have b81 : ¬ v 81 := u9x2 (d14185 v h) b40 (neg2 b102) b90 b89 b612 b369 b321 (neg2 b62)
  have b30 : v 30 := u2x1 h.g7.c677 (neg2 b117)
  have b61 : ¬ v 61 := u24x14 (d14172 v h) (neg2 b38) (neg2 b16) b334 b286 (neg2 b102) (neg2 b36) b26 (neg2 b21) b81 b7 b1 b90 b89 (neg2 b137) b4 (neg2 b3) b8 (neg2 b35) (neg2 b378) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b27 : ¬ v 27 := u4x0 h.g5.c436 (neg2 b30) (neg2 b35) (neg2 b38)
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b54 : ¬ v 54 := u9x0 (d14188 v h) (neg2 b38) b59 (neg2 b377) b7 (neg2 b36) (neg2 b35) (neg2 b378) b5
  have b238 : ¬ v 238 := u2x0 h.g13.c1134 b94
  have b132 : ¬ v 132 := u2x0 h.g8.c719 b54
  have b49 : v 49 := u6x4 (d9804 v h) b58 (neg2 b77) b132 b133 b134
  have b52 : ¬ v 52 := u4x3 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b49)
  have b56 : ¬ v 56 := u4x3 h.g3.c287 (neg2 b3) (neg2 b16) (neg2 b49)
  have b239 : v 239 := u6x5 (d9876 v h) b80 (neg2 b77) b52 b238 b237
  exact u2x2 h.g13.c1139 (neg2 b239) b56

theorem d14196 (v : Nat → Prop) (h : Inputs v) : ¬ v 16 ∨ ¬ v 137 ∨ ¬ v 3 ∨ v 443 ∨ v 19 ∨ v 8 ∨ ¬ v 378 ∨ v 24 ∨ ¬ v 18 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b476 : v 476 := u5x0 (d14093 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b444 : ¬ v 444 := u11x0 (d14186 v h) (neg2 b3) b19 b8 (neg2 b378) b24 (neg2 b18) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b20 : v 20 := u5x0 (d14152 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b2 : v 2 := u3x2 h.g8.c761 (neg2 b137) (neg2 b84)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b98 : ¬ v 98 := u5x0 (d10323 v h) b7 b208 b207 b206
  have b134 : ¬ v 134 := u2x0 h.g8.c723 b98
  have b90 : ¬ v 90 := u5x0 (d11611 v h) (neg2 b69) (neg2 b137) (neg2 b17) (neg2 b18)
  have b89 : ¬ v 89 := u5x0 (d11592 v h) (neg2 b137) (neg2 b69) (neg2 b18) (neg2 b17)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b35 : v 35 := u8x0 (d14166 v h) (neg2 b378) b24 (neg2 b18) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b369 : ¬ v 369 := u3x0 h.g22.c2011 (neg2 b93) b24
  have b321 : ¬ v 321 := u3x0 h.g18.c1639 (neg2 b93) b24
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b40 : ¬ v 40 := u4x3 h.g2.c242 (neg2 b6) (neg2 b16) (neg2 b35)
  have b58 : ¬ v 58 := u14x0 (d14194 v h) (neg2 b16) (neg2 b137) (neg2 b3) b443 b19 b8 (neg2 b378) b24 (neg2 b18) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b21 : ¬ v 21 := u18x0 (d14195 v h) b58 (neg2 b16) b134 (neg2 b137) (neg2 b29) b119 (neg2 b102) (neg2 b36) (neg2 b3) b8 (neg2 b378) b24 (neg2 b18) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b81 : v 81 := u6x0 (d9888 v h) (neg2 b73) b259 b21 b257 b258
  have b612 : ¬ v 612 := u2x0 h.g39.c3436 (neg2 b81)
  exact u9x9 (d14185 v h) b40 (neg2 b102) (neg2 b81) b90 b89 b612 b369 b321 (neg2 b62)

theorem d14197 (v : Nat → Prop) (h : Inputs v) : ¬ v 137 ∨ ¬ v 3 ∨ v 443 ∨ v 19 ∨ v 8 ∨ ¬ v 378 ∨ v 24 ∨ ¬ v 18 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b476 : v 476 := u5x0 (d14093 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b444 : ¬ v 444 := u11x0 (d14186 v h) (neg2 b3) b19 b8 (neg2 b378) b24 (neg2 b18) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b35 : v 35 := u8x0 (d14166 v h) (neg2 b378) b24 (neg2 b18) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b321 : ¬ v 321 := u3x0 h.g18.c1639 (neg2 b93) b24
  have b20 : v 20 := u5x0 (d14152 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b318 : ¬ v 318 := u2x0 h.g18.c1610 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b2 : v 2 := u3x2 h.g8.c761 (neg2 b137) (neg2 b84)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b16 : ¬ v 16 := u13x0 (d14196 v h) (neg2 b137) (neg2 b3) b443 b19 b8 (neg2 b378) b24 (neg2 b18) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b317 : ¬ v 317 := u11x0 (d12671 v h) b321 b543 b373 b16 b544 (neg2 b17) (neg2 b137) (neg2 b18) b318 (neg2 b69)
  have b218 : v 218 := u6x2 (d9860 v h) b80 (neg2 b72) b219 b8 b217
  have b575 : ¬ v 575 := u8x7 (d11603 v h) b24 (neg2 b173) b317 (neg2 b69) (neg2 b137) (neg2 b376) (neg2 b18)
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b94 : v 94 := u2x1 h.g12.c1078 (neg2 b218)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b28 : ¬ v 28 := u4x1 h.g5.c434 (neg2 b27) (neg2 b35) (neg2 b36)
  have b31 : ¬ v 31 := u4x3 h.g2.c213 (neg2 b6) (neg2 b14) (neg2 b27)
  have b607 : ¬ v 607 := u2x0 (d8418 v h) b25
  have b608 : ¬ v 608 := u3x0 h.g38.c3399 (neg2 b62) b28
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b610 : v 610 := u5x1 (d10263 v h) b317 b608 (neg2 b101) b607
  have b576 : ¬ v 576 := u2x0 h.g35.c3056 b65
  have b365 : v 365 := u2x1 h.g38.c3411 (neg2 b610)
  have b445 : v 445 := u5x2 (d10349 v h) b24 (neg2 b365) b443 b444
  have b578 : ¬ v 578 := u3x0 h.g35.c3080 (neg2 b365) b24
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  exact u6x6 (d10203 v h) b19 (neg2 b287) b576 b578 b575 (neg2 b93)

theorem d14198 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 16 ∨ ¬ v 138 ∨ v 444 ∨ ¬ v 3 ∨ v 443 ∨ v 19 ∨ v 571 ∨ v 411 ∨ v 572 ∨ ¬ v 35 ∨ v 24 ∨ ¬ v 18 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b571 : ¬ v 571 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b572 : ¬ v 572 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b476 : v 476 := u5x0 (d14093 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b20 : v 20 := u5x0 (d14152 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b5 : ¬ v 5 := u4x0 (d13879 v h) (neg2 b6) (neg2 b17) (neg2 b69)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b27 : v 27 := u10x0 (d14193 v h) (neg2 b58) (neg2 b101) b444 b443 b339 b291 (neg2 b62) b5 (neg2 b84)
  have b28 : ¬ v 28 := u4x1 h.g5.c434 (neg2 b27) (neg2 b35) (neg2 b36)
  have b37 : ¬ v 37 := u4x3 h.g5.c435 (neg2 b27) (neg2 b29) (neg2 b35)
  have b10 : ¬ v 10 := u4x1 h.g2.c211 (neg2 b6) (neg2 b27) (neg2 b29)
  have b32 : ¬ v 32 := u4x3 h.g2.c214 (neg2 b6) (neg2 b16) (neg2 b27)
  have b608 : ¬ v 608 := u3x0 h.g38.c3399 (neg2 b62) b28
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b508 : v 508 := u10x2 (d14012 v h) (neg2 b102) (neg2 b379) b612 b34 b37 b10 b411 b507 b60
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b65 : ¬ v 65 := u5x0 (d14191 v h) (neg2 b27) (neg2 b508) (neg2 b35) (neg2 b476)
  have b21 : v 21 := u6x3 (d9888 v h) b81 (neg2 b73) b259 b257 b258
  have b576 : ¬ v 576 := u2x0 h.g35.c3056 b65
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b414 : ¬ v 414 := u16x0 (d13700 v h) b443 (neg2 b138) b34 b571 b4 (neg2 b3) b575 b19 b572 b444 b576 b612 (neg2 b102) (neg2 b17) (neg2 b93)
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b610 : v 610 := u6x2 (d10269 v h) (neg2 b281) b26 b608 (neg2 b101) b607
  have b365 : v 365 := u2x1 h.g38.c3411 (neg2 b610)
  have b445 : v 445 := u5x2 (d10349 v h) b24 (neg2 b365) b443 b444
  have b578 : ¬ v 578 := u3x0 h.g35.c3080 (neg2 b365) b24
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  exact u6x6 (d10203 v h) b19 (neg2 b287) b576 b578 b575 (neg2 b93)

theorem d14199 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ v 58 ∨ ¬ v 16 ∨ v 273 ∨ v 268 ∨ ¬ v 92 ∨ v 208 ∨ ¬ v 3 ∨ v 8 ∨ ¬ v 378 ∨ ¬ v 18 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 91 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inl z))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b273 : ¬ v 273 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b268 : ¬ v 268 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b571 : ¬ v 571 := u3x0 h.g34.c3011 (neg2 b378) b8
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b539 : ¬ v 539 := u4x0 (d11399 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b77 : v 77 := u2x0 h.g18.c1655 (neg2 b62)
  have b76 : v 76 := u2x0 h.g14.c1283 (neg2 b62)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b272 : ¬ v 272 := u2x0 h.g14.c1269 b88
  have b267 : ¬ v 267 := u2x0 h.g14.c1255 b88
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b347 : ¬ v 347 := u11x0 (d13772 v h) b33 b34 b10 b4 (neg2 b92) b571 b411 (neg2 b18) (neg2 b17) b60
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b63 : v 63 := u7x2 (d13506 v h) b347 b33 b34 (neg2 b17) (neg2 b18) (neg2 b376)
  have b612 : ¬ v 612 := u3x0 h.g39.c3441 (neg2 b63) b37
  have b508 : v 508 := u9x0 (d13822 v h) b612 b347 b37 b34 (neg2 b102) b411 b507 b60
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b49 : ¬ v 49 := u9x0 (d11920 v h) (neg2 b16) b273 (neg2 b21) b272 (neg2 b3) (neg2 b17) b81 (neg2 b77)
  have b41 : ¬ v 41 := u9x0 (d11921 v h) (neg2 b16) b268 (neg2 b21) b267 (neg2 b3) (neg2 b17) b81 (neg2 b76)
  have b7 : v 7 := u11x0 (d14156 v h) (neg2 b38) b58 (neg2 b36) b208 b49 b41 (neg2 b378) (neg2 b62) b91 (neg2 b69)
  have b2 : ¬ v 2 := u4x0 h.g0.c37 (neg2 b7) (neg2 b18) (neg2 b20)
  have b1 : ¬ v 1 := u4x0 h.g0.c31 (neg2 b7) (neg2 b17) (neg2 b20)
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  have b540 : v 540 := u7x2 (d14106 v h) b1 b2 b59 b411 b539 (neg2 b69)
  exact u3x3 h.g31.c2683 (neg2 b540) (neg2 b63) b9

theorem d14200 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 253 ∨ v 218 ∨ v 444 ∨ ¬ v 3 ∨ v 443 ∨ v 19 ∨ v 8 ∨ v 259 ∨ ¬ v 18 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inl z))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b259 : ¬ v 259 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b476 : v 476 := u5x0 (d14093 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b20 : v 20 := u5x0 (d14152 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b342 : ¬ v 342 := u2x0 h.g20.c1800 (neg2 b62)
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b294 : ¬ v 294 := u2x0 h.g16.c1428 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b576 : ¬ v 576 := u12x1 (d13808 v h) (neg2 b3) b21 b343 b342 b295 b294 (neg2 b18) (neg2 b20) (neg2 b6) (neg2 b17) (neg2 b69)
  have b81 : v 81 := u6x0 (d9888 v h) (neg2 b73) b259 b21 b257 b258
  have b575 : ¬ v 575 := u10x0 (d13743 v h) b88 b21 (neg2 b29) b253 b218 b8 (neg2 b3) (neg2 b17) (neg2 b69)
  have b508 : v 508 := u9x2 (d13753 v h) b575 b21 b576 b19 b443 b444 b507 (neg2 b93)
  exact u2x2 h.g29.c2552 (neg2 b508) (neg2 b81)

theorem d14201 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 443 ∨ v 19 ∨ v 8 ∨ ¬ v 378 ∨ v 24 ∨ ¬ v 18 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b571 : ¬ v 571 := u3x0 h.g34.c3011 (neg2 b378) b8
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b476 : v 476 := u5x0 (d14093 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b572 : ¬ v 572 := u3x0 h.g34.c3020 (neg2 b62) b8
  have b35 : v 35 := u8x0 (d14166 v h) (neg2 b378) b24 (neg2 b18) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b20 : v 20 := u5x0 (d14152 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b5 : ¬ v 5 := u4x0 (d13879 v h) (neg2 b6) (neg2 b17) (neg2 b69)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b444 : ¬ v 444 := u11x0 (d14186 v h) (neg2 b3) b19 b8 (neg2 b378) b24 (neg2 b18) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b137 : ¬ v 137 := u12x0 (d14197 v h) (neg2 b3) b443 b19 b8 (neg2 b378) b24 (neg2 b18) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b95 : ¬ v 95 := u3x1 h.g9.c771 (neg2 b138) b34
  have b218 : ¬ v 218 := u2x0 h.g12.c1079 (neg2 b92)
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b268 : ¬ v 268 := u2x0 h.g14.c1258 b95
  have b273 : ¬ v 273 := u2x0 h.g14.c1272 b95
  have b21 : v 21 := u14x0 (d14200 v h) b253 b218 b444 (neg2 b3) b443 b19 b8 b259 (neg2 b18) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b219 : v 219 := u6x3 (d9860 v h) b80 (neg2 b72) b218 b8 b217
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b58 : ¬ v 58 := u17x0 (d14198 v h) (neg2 b16) (neg2 b138) b444 (neg2 b3) b443 b19 b571 b411 b572 (neg2 b35) b24 (neg2 b18) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  exact u17x17 (d14199 v h) (neg2 b21) b58 (neg2 b16) b273 b268 (neg2 b92) b208 (neg2 b3) b8 (neg2 b378) (neg2 b18) (neg2 b20) (neg2 b476) b33 b91 (neg2 b17) (neg2 b69)

theorem d14202 (v : Nat → Prop) (h : Inputs v) : v 1 ∨ v 325 ∨ v 277 ∨ ¬ v 58 ∨ v 328 ∨ v 280 ∨ v 279 ∨ v 327 ∨ ¬ v 62 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : ¬ v 1 := fun z => rejected (Or.inl z)
  have b325 : ¬ v 325 := fun z => rejected (Or.inr (Or.inl z))
  have b277 : ¬ v 277 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b279 : ¬ v 279 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b327 : ¬ v 327 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b324 : ¬ v 324 := u2x0 h.g19.c1665 (neg2 b62)
  have b276 : ¬ v 276 := u2x0 h.g14.c1293 (neg2 b62)
  have b275 : ¬ v 275 := u7x6 (d10008 v h) (neg2 b84) b1 b280 b277 b276 b279
  have b323 : ¬ v 323 := u7x6 (d10064 v h) (neg2 b84) b1 b328 b325 b324 b327
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  exact u3x3 (d9261 v h) (neg2 b58) b375 b374

theorem d14203 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 16 ∨ v 34 ∨ v 159 ∨ v 154 ∨ ¬ v 29 ∨ ¬ v 101 ∨ v 3 ∨ v 443 ∨ v 19 ∨ v 411 ∨ ¬ v 35 ∨ v 259 ∨ ¬ v 18 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b259 : ¬ v 259 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b279 : ¬ v 279 := u3x0 h.g15.c1321 (neg2 b92) b3
  have b327 : ¬ v 327 := u3x0 h.g19.c1693 (neg2 b92) b3
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b444 : ¬ v 444 := u4x0 (d13658 v h) (neg2 b138) b411 b60
  have b333 : ¬ v 333 := u3x0 (d11516 v h) (neg2 b6) (neg2 b138)
  have b285 : ¬ v 285 := u3x0 (d12426 v h) (neg2 b138) (neg2 b173)
  have b157 : ¬ v 157 := u2x0 h.g9.c827 b85
  have b152 : ¬ v 152 := u2x0 h.g9.c813 b85
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b476 : v 476 := u5x0 (d14093 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b5 : ¬ v 5 := u4x0 (d13879 v h) (neg2 b6) (neg2 b17) (neg2 b69)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b27 : v 27 := u10x0 (d14193 v h) (neg2 b58) (neg2 b101) b444 b443 b339 b291 (neg2 b62) b5 (neg2 b84)
  have b37 : ¬ v 37 := u4x3 h.g5.c435 (neg2 b27) (neg2 b29) (neg2 b35)
  have b10 : ¬ v 10 := u4x1 h.g2.c211 (neg2 b6) (neg2 b27) (neg2 b29)
  have b32 : ¬ v 32 := u4x3 h.g2.c214 (neg2 b6) (neg2 b16) (neg2 b27)
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b508 : v 508 := u10x2 (d14012 v h) (neg2 b102) (neg2 b379) b612 b34 b37 b10 b411 b507 b60
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b21 : v 21 := u6x3 (d9888 v h) b81 (neg2 b73) b259 b257 b258
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b78 : v 78 := u10x0 (d14173 v h) b152 b157 b154 b159 b34 b26 (neg2 b27) (neg2 b35) (neg2 b62)
  have b277 : ¬ v 277 := u3x0 h.g15.c1307 (neg2 b78) b3
  have b325 : ¬ v 325 := u3x0 h.g19.c1679 (neg2 b78) b3
  have b1 : v 1 := u10x0 (d14202 v h) b325 b277 (neg2 b58) b328 b280 b279 b327 (neg2 b62) (neg2 b84)
  have b2 : ¬ v 2 := u4x1 h.g0.c29 (neg2 b1) (neg2 b17) (neg2 b18)
  have b283 : ¬ v 283 := u3x0 h.g15.c1351 (neg2 b58) b2
  have b331 : ¬ v 331 := u3x0 h.g19.c1723 (neg2 b58) b2
  exact u10x10 (d14117 v h) b26 b331 b283 b2 b333 b285 b411 (neg2 b101) (neg2 b62) (neg2 b69)

theorem d14204 (v : Nat → Prop) (h : Inputs v) : ¬ v 98 ∨ v 208 ∨ v 444 ∨ v 243 ∨ v 443 ∨ v 19 ∨ v 259 ∨ ¬ v 18 ∨ ¬ v 20 ∨ ¬ v 73 ∨ v 257 ∨ v 507 ∨ v 5 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b98 : v 98 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b259 : ¬ v 259 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b257 : ¬ v 257 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b7 : v 7 := u5x1 (d10323 v h) (neg2 b98) b208 b207 b206
  have b9 : v 9 := u5x1 (d10004 v h) (neg2 b98) b243 b242 b241
  have b292 : ¬ v 292 := u3x0 h.g16.c1417 (neg2 b98) b5
  have b340 : ¬ v 340 := u3x0 h.g20.c1789 (neg2 b98) b5
  have b21 : ¬ v 21 := u4x3 h.g0.c47 (neg2 b7) (neg2 b9) (neg2 b20)
  have b508 : v 508 := u14x7 (d14083 v h) b21 b444 b443 b19 (neg2 b20) b340 b292 (neg2 b36) (neg2 b18) b507 b5 (neg2 b17) (neg2 b69)
  have b81 : v 81 := u6x0 (d9888 v h) (neg2 b73) b259 b21 b257 b258
  exact u2x2 h.g29.c2552 (neg2 b508) (neg2 b81)

theorem d14205 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ v 34 ∨ v 159 ∨ v 154 ∨ ¬ v 29 ∨ ¬ v 101 ∨ v 3 ∨ v 443 ∨ v 19 ∨ v 411 ∨ ¬ v 35 ∨ v 259 ∨ ¬ v 18 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b259 : ¬ v 259 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b444 : ¬ v 444 := u4x0 (d13658 v h) (neg2 b138) b411 b60
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b476 : v 476 := u5x0 (d14093 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b5 : ¬ v 5 := u4x0 (d13879 v h) (neg2 b6) (neg2 b17) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b27 : v 27 := u10x0 (d14193 v h) (neg2 b58) (neg2 b101) b444 b443 b339 b291 (neg2 b62) b5 (neg2 b84)
  have b16 : ¬ v 16 := u18x1 (d14203 v h) (neg2 b58) b34 b159 b154 (neg2 b29) (neg2 b101) b3 b443 b19 b411 (neg2 b35) b259 (neg2 b18) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b37 : ¬ v 37 := u4x3 h.g5.c435 (neg2 b27) (neg2 b29) (neg2 b35)
  have b10 : ¬ v 10 := u4x1 h.g2.c211 (neg2 b6) (neg2 b27) (neg2 b29)
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b81 : v 81 := u6x0 (d9884 v h) (neg2 b72) b254 b10 b252 b253
  have b612 : ¬ v 612 := u2x0 h.g39.c3436 (neg2 b81)
  have b508 : ¬ v 508 := u2x0 h.g29.c2552 (neg2 b81)
  exact u10x10 (d14012 v h) (neg2 b102) (neg2 b379) b508 b612 b34 b37 b10 b411 b507 b60

theorem d14206 (v : Nat → Prop) (h : Inputs v) : v 443 ∨ v 19 ∨ v 8 ∨ ¬ v 378 ∨ v 24 ∨ ¬ v 18 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b443 : ¬ v 443 := fun z => rejected (Or.inl z)
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b35 : v 35 := u8x0 (d14166 v h) (neg2 b378) b24 (neg2 b18) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b20 : v 20 := u5x0 (d14152 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b476 : v 476 := u5x0 (d14093 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b5 : ¬ v 5 := u4x0 (d13879 v h) (neg2 b6) (neg2 b17) (neg2 b69)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b108 : ¬ v 108 := u2x0 h.g7.c650 b91
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b3 : ¬ v 3 := u11x0 (d14201 v h) b443 b19 b8 (neg2 b378) b24 (neg2 b18) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b444 : ¬ v 444 := u4x0 (d13658 v h) (neg2 b138) b411 b60
  have b208 : ¬ v 208 := u3x0 h.g12.c1045 (neg2 b92) b8
  have b99 : ¬ v 99 := u5x3 (d11095 v h) b8 b207 (neg2 b92) b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x2 (d10535 v h) b208 (neg2 b138) b207
  have b154 : ¬ v 154 := u2x0 h.g9.c819 b99
  have b159 : ¬ v 159 := u2x0 h.g9.c833 b99
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b98 : ¬ v 98 := u15x0 (d14204 v h) b208 b444 b243 b443 b19 b259 (neg2 b18) (neg2 b20) (neg2 b73) b257 b507 b5 (neg2 b17) (neg2 b69)
  have b109 : ¬ v 109 := u2x0 h.g7.c653 b98
  have b58 : ¬ v 58 := u17x0 (d14205 v h) b34 b159 b154 (neg2 b29) (neg2 b101) b3 b443 b19 b411 (neg2 b35) b259 (neg2 b18) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b107 : v 107 := u6x5 (d9784 v h) b58 (neg2 b72) b109 b108 b3
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b12 : v 12 := u2x1 h.g7.c649 (neg2 b107)
  exact u4x4 h.g2.c240 (neg2 b6) (neg2 b12) (neg2 b35) (neg2 b38)

theorem d14207 (v : Nat → Prop) (h : Inputs v) : ¬ v 443 ∨ v 543 ∨ v 411 ∨ v 8 ∨ ¬ v 35 ∨ v 24 ∨ ¬ v 18 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b443 : v 443 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inl z))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b539 : ¬ v 539 := u4x0 (d11399 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b366 : ¬ v 366 := u2x0 h.g22.c1982 (neg2 b62)
  have b318 : ¬ v 318 := u2x0 h.g18.c1610 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b82 : ¬ v 82 := u2x1 h.g26.c2290 (neg2 b443)
  have b81 : ¬ v 81 := u2x1 h.g26.c2289 (neg2 b443)
  have b83 : ¬ v 83 := u2x1 h.g26.c2291 (neg2 b443)
  have b382 : ¬ v 382 := u3x1 h.g26.c2298 (neg2 b443) b24
  have b138 : ¬ v 138 := u3x2 (d10454 v h) b411 (neg2 b443)
  have b319 : ¬ v 319 := u2x0 h.g18.c1621 b82
  have b21 : v 21 := u6x3 (d9888 v h) b81 (neg2 b73) b259 b257 b258
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b66 : v 66 := u2x1 h.g37.c3247 b382
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b32 : v 32 := u3x2 h.g28.c2433 (neg2 b476) (neg2 b66)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b89 : ¬ v 89 := u5x0 (d11592 v h) (neg2 b137) (neg2 b69) (neg2 b18) (neg2 b17)
  have b90 : ¬ v 90 := u5x0 (d11611 v h) (neg2 b69) (neg2 b137) (neg2 b17) (neg2 b18)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b612 : ¬ v 612 := u11x3 (d11598 v h) (neg2 b62) b9 (neg2 b21) b7 (neg2 b20) b1 (neg2 b84) b507 b539 (neg2 b17)
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b63 : v 63 := u7x0 (d13534 v h) b33 b9 b540 b373 b1 (neg2 b84)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b94 : v 94 := u14x0 (d13910 v h) b90 b89 b612 (neg2 b2) b367 b319 b366 b318 (neg2 b57) b80 b7 (neg2 b18) (neg2 b69)
  have b508 : v 508 := u10x2 (d13573 v h) b411 (neg2 b63) b8 b10 (neg2 b62) b543 b507 b4 (neg2 b85)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b40 : v 40 := u3x2 h.g29.c2559 (neg2 b508) (neg2 b66)
  exact u4x4 h.g5.c438 (neg2 b27) (neg2 b32) (neg2 b35) (neg2 b40)

theorem d14208 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 378 ∨ v 24 ∨ ¬ v 18 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b35 : v 35 := u8x0 (d14166 v h) (neg2 b378) b24 (neg2 b18) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b475 : ¬ v 475 := u4x0 (d13466 v h) (neg2 b17) (neg2 b18) (neg2 b376)
  have b20 : v 20 := u5x0 (d14152 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b476 : v 476 := u5x0 (d14093 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b342 : ¬ v 342 := u2x0 h.g20.c1800 (neg2 b62)
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b294 : ¬ v 294 := u2x0 h.g16.c1428 (neg2 b62)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b443 : ¬ v 443 := u12x0 (d14207 v h) b543 b411 b8 (neg2 b35) b24 (neg2 b18) (neg2 b20) (neg2 b476) b33 (neg2 b17) (neg2 b69)
  have b19 : v 19 := u10x1 (d14206 v h) b443 b8 (neg2 b378) b24 (neg2 b18) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b243 : ¬ v 243 := u3x0 (d11414 v h) (neg2 b19) (neg2 b173)
  have b3 : ¬ v 3 := u4x0 h.g2.c170 (neg2 b6) (neg2 b17) (neg2 b19)
  have b36 : ¬ v 36 := u4x3 h.g4.c350 (neg2 b19) (neg2 b20) (neg2 b35)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b444 : v 444 := u13x1 (d13807 v h) b36 b8 b443 (neg2 b102) b343 b342 b295 b294 b475 (neg2 b18) (neg2 b20) (neg2 b69)
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : ¬ v 138 := u4x1 (d13658 v h) (neg2 b444) b411 b60
  exact u3x3 (d10443 v h) (neg2 b69) b137 b138

theorem d14209 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ v 24 ∨ ¬ v 18 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b20 : v 20 := u5x0 (d14152 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b476 : v 476 := u5x0 (d14093 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b35 : v 35 := u8x0 (d14166 v h) (neg2 b378) b24 (neg2 b18) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b8 : v 8 := u8x0 (d14208 v h) (neg2 b378) b24 (neg2 b18) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b36 : ¬ v 36 := u4x3 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b35)
  have b3 : ¬ v 3 := u4x0 h.g2.c171 (neg2 b8) (neg2 b17) (neg2 b20)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b443 : ¬ v 443 := u3x1 (d10454 v h) b411 (neg2 b138)
  have b444 : ¬ v 444 := u4x0 (d13658 v h) (neg2 b138) b411 b60
  exact u5x5 (d7213 v h) (neg2 b476) b443 (neg2 b208) b444 (neg2 b173)

theorem d14210 (v : Nat → Prop) (h : Inputs v) : ¬ v 137 ∨ ¬ v 35 ∨ v 367 ∨ ¬ v 21 ∨ v 319 ∨ v 58 ∨ v 369 ∨ v 321 ∨ ¬ v 18 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 91 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b367 : ¬ v 367 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b319 : ¬ v 319 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b369 : ¬ v 369 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b321 : ¬ v 321 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b539 : ¬ v 539 := u4x0 (d11399 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b366 : ¬ v 366 := u2x0 h.g22.c1982 (neg2 b62)
  have b318 : ¬ v 318 := u2x0 h.g18.c1610 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b2 : v 2 := u3x2 h.g8.c761 (neg2 b137) (neg2 b84)
  have b89 : ¬ v 89 := u5x0 (d11592 v h) (neg2 b137) (neg2 b69) (neg2 b18) (neg2 b17)
  have b90 : ¬ v 90 := u5x0 (d11611 v h) (neg2 b69) (neg2 b137) (neg2 b17) (neg2 b18)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b317 : ¬ v 317 := u5x1 (d10056 v h) b89 b318 b319 b321
  have b365 : ¬ v 365 := u5x1 (d10112 v h) b90 b367 b366 b369
  have b595 : ¬ v 595 := u2x0 (d8413 v h) b1
  have b612 : ¬ v 612 := u11x3 (d11598 v h) (neg2 b62) b9 (neg2 b21) b7 (neg2 b20) b1 (neg2 b84) b507 b539 (neg2 b17)
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b596 : ¬ v 596 := u3x0 h.g37.c3276 (neg2 b62) b7
  have b63 : v 63 := u7x0 (d13534 v h) b33 b9 b540 b373 b1 (neg2 b84)
  have b598 : ¬ v 598 := u2x0 h.g37.c3288 b365
  have b94 : v 94 := u14x0 (d13910 v h) b90 b89 b612 (neg2 b2) b367 b319 b366 b318 (neg2 b57) b80 b7 (neg2 b18) (neg2 b69)
  have b29 : v 29 := u3x2 h.g27.c2430 (neg2 b476) (neg2 b63)
  have b98 : ¬ v 98 := u5x1 (d10239 v h) b317 b595 b596 b598
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b119 : ¬ v 119 := u2x0 h.g8.c681 b98
  have b124 : ¬ v 124 := u2x0 h.g8.c695 b98
  have b117 : v 117 := u6x3 (d9793 v h) b58 (neg2 b74) b119 b25 b118
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b30 : v 30 := u2x1 h.g7.c677 (neg2 b117)
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  exact u4x4 h.g5.c436 (neg2 b27) (neg2 b30) (neg2 b35) (neg2 b38)

theorem d14211 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 138 ∨ v 367 ∨ ¬ v 21 ∨ v 319 ∨ v 81 ∨ v 369 ∨ v 321 ∨ ¬ v 18 ∨ ¬ v 20 ∨ ¬ v 62 ∨ v 272 ∨ v 267 ∨ v 252 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b367 : ¬ v 367 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b319 : ¬ v 319 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b369 : ¬ v 369 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b321 : ¬ v 321 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b272 : ¬ v 272 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b267 : ¬ v 267 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b366 : ¬ v 366 := u2x0 h.g22.c1982 (neg2 b62)
  have b77 : v 77 := u2x0 h.g18.c1655 (neg2 b62)
  have b318 : ¬ v 318 := u2x0 h.g18.c1610 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b76 : v 76 := u2x0 h.g14.c1283 (neg2 b62)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b208 : ¬ v 208 := u3x0 h.g12.c1045 (neg2 b92) b8
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x2 (d10535 v h) b208 (neg2 b138) b207
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b95 : ¬ v 95 := u3x1 h.g9.c771 (neg2 b138) b34
  have b607 : ¬ v 607 := u3x0 h.g38.c3388 (neg2 b376) b26
  have b608 : ¬ v 608 := u3x0 h.g38.c3399 (neg2 b62) b28
  have b268 : ¬ v 268 := u2x0 h.g14.c1258 b95
  have b273 : ¬ v 273 := u2x0 h.g14.c1272 b95
  have b41 : ¬ v 41 := u9x0 (d11921 v h) (neg2 b16) b268 (neg2 b21) b267 (neg2 b3) (neg2 b17) b81 (neg2 b76)
  have b49 : ¬ v 49 := u9x0 (d11920 v h) (neg2 b16) b273 (neg2 b21) b272 (neg2 b3) (neg2 b17) b81 (neg2 b77)
  have b89 : ¬ v 89 := u3x1 h.g7.c627 (neg2 b69) b41
  have b90 : ¬ v 90 := u3x1 h.g7.c628 (neg2 b69) b49
  have b317 : ¬ v 317 := u5x1 (d10056 v h) b89 b318 b319 b321
  have b365 : ¬ v 365 := u5x1 (d10112 v h) b90 b367 b366 b369
  have b610 : v 610 := u5x1 (d10263 v h) b317 b608 (neg2 b101) b607
  exact u2x2 h.g38.c3411 (neg2 b610) b365

theorem d14212 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ v 24 ∨ ¬ v 18 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b378 : ¬ v 378 := u7x0 (d14209 v h) b24 (neg2 b18) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b476 : v 476 := u5x0 (d14093 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b81 : ¬ v 81 := u2x1 h.g27.c2406 b378
  have b21 : v 21 := u6x3 (d9888 v h) b81 (neg2 b73) b259 b257 b258
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b319 : ¬ v 319 := u2x0 h.g18.c1621 b82
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b369 : ¬ v 369 := u3x0 h.g22.c2011 (neg2 b93) b24
  have b321 : ¬ v 321 := u3x0 h.g18.c1639 (neg2 b93) b24
  have b20 : v 20 := u5x0 (d14152 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b272 : ¬ v 272 := u2x0 h.g14.c1269 b88
  have b267 : ¬ v 267 := u2x0 h.g14.c1255 b88
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b5 : ¬ v 5 := u4x0 (d13879 v h) (neg2 b6) (neg2 b17) (neg2 b69)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b108 : ¬ v 108 := u2x0 h.g7.c650 b91
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b137 : ¬ v 137 := u15x0 (d14210 v h) (neg2 b35) b367 (neg2 b21) b319 b58 b369 b321 (neg2 b18) (neg2 b20) (neg2 b476) b33 b91 (neg2 b17) (neg2 b69)
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b12 : ¬ v 12 := u4x1 h.g2.c240 (neg2 b6) (neg2 b35) (neg2 b38)
  have b107 : ¬ v 107 := u2x0 h.g7.c649 b12
  have b3 : ¬ v 3 := u16x0 (d14211 v h) (neg2 b138) b367 (neg2 b21) b319 b81 b369 b321 (neg2 b18) (neg2 b20) (neg2 b62) b272 b267 b252 (neg2 b17) (neg2 b69)
  have b109 : v 109 := u6x2 (d9784 v h) b58 (neg2 b72) b108 b3 b107
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b98 : v 98 := u2x1 h.g7.c653 (neg2 b109)
  have b443 : ¬ v 443 := u3x1 (d10454 v h) b411 (neg2 b138)
  have b444 : ¬ v 444 := u4x0 (d13658 v h) (neg2 b138) b411 b60
  have b9 : v 9 := u5x1 (d10004 v h) (neg2 b98) b243 b242 b241
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  exact u5x5 (d10323 v h) (neg2 b98) b7 b208 b207 b206

theorem d14213 (v : Nat → Prop) (h : Inputs v) : v 138 ∨ ¬ v 102 ∨ v 367 ∨ ¬ v 21 ∨ v 319 ∨ v 369 ∨ v 321 ∨ ¬ v 18 ∨ ¬ v 20 ∨ ¬ v 62 ∨ v 507 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b138 : ¬ v 138 := fun z => rejected (Or.inl z)
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b367 : ¬ v 367 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b319 : ¬ v 319 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b369 : ¬ v 369 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b321 : ¬ v 321 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b539 : ¬ v 539 := u4x0 (d11399 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b366 : ¬ v 366 := u2x0 h.g22.c1982 (neg2 b62)
  have b318 : ¬ v 318 := u2x0 h.g18.c1610 (neg2 b62)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b89 : ¬ v 89 := u5x0 (d11592 v h) (neg2 b137) (neg2 b69) (neg2 b18) (neg2 b17)
  have b90 : ¬ v 90 := u5x0 (d11611 v h) (neg2 b69) (neg2 b137) (neg2 b17) (neg2 b18)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b317 : ¬ v 317 := u5x1 (d10056 v h) b89 b318 b319 b321
  have b365 : ¬ v 365 := u5x1 (d10112 v h) b90 b367 b366 b369
  have b612 : ¬ v 612 := u11x3 (d11598 v h) (neg2 b62) b9 (neg2 b21) b7 (neg2 b20) b1 (neg2 b84) b507 b539 (neg2 b17)
  have b614 : ¬ v 614 := u2x0 h.g39.c3452 b365
  exact u4x4 (d10271 v h) b317 b614 b612 (neg2 b102)

theorem d14214 (v : Nat → Prop) (h : Inputs v) : v 24 ∨ ¬ v 18 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : ¬ v 24 := fun z => rejected (Or.inl z)
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b20 : v 20 := u5x0 (d14152 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b476 : v 476 := u5x0 (d14093 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b272 : ¬ v 272 := u2x0 h.g14.c1269 b88
  have b267 : ¬ v 267 := u2x0 h.g14.c1255 b88
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b5 : ¬ v 5 := u4x0 (d13879 v h) (neg2 b6) (neg2 b17) (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b321 : ¬ v 321 := u3x0 h.g18.c1639 (neg2 b93) b24
  have b369 : ¬ v 369 := u3x0 h.g22.c2011 (neg2 b93) b24
  have b378 : ¬ v 378 := u7x0 (d14209 v h) b24 (neg2 b18) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b81 : ¬ v 81 := u2x1 h.g27.c2406 b378
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b319 : ¬ v 319 := u2x0 h.g18.c1621 b82
  have b21 : v 21 := u6x3 (d9888 v h) b81 (neg2 b73) b259 b257 b258
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b35 : ¬ v 35 := u7x0 (d14212 v h) b24 (neg2 b18) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b138 : v 138 := u13x0 (d14213 v h) (neg2 b102) b367 (neg2 b21) b319 b369 b321 (neg2 b18) (neg2 b20) (neg2 b62) b507 (neg2 b17) (neg2 b69)
  have b339 : ¬ v 339 := u4x0 (d11567 v h) (neg2 b138) (neg2 b173) (neg2 b18)
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  have b3 : ¬ v 3 := u16x0 (d14211 v h) (neg2 b138) b367 (neg2 b21) b319 b81 b369 b321 (neg2 b18) (neg2 b20) (neg2 b62) b272 b267 b252 (neg2 b17) (neg2 b69)
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b443 : ¬ v 443 := u3x1 (d10454 v h) b411 (neg2 b138)
  have b444 : ¬ v 444 := u4x0 (d13658 v h) (neg2 b138) b411 b60
  exact u12x12 (d14086 v h) b35 (neg2 b102) b444 b443 b339 b291 b337 b289 b336 b288 b5 (neg2 b84)

theorem d14215 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 137 ∨ v 411 ∨ ¬ v 3 ∨ ¬ v 35 ∨ ¬ v 18 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b2 : v 2 := u3x2 h.g8.c761 (neg2 b137) (neg2 b84)
  have b476 : v 476 := u5x0 (d14093 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b20 : v 20 := u5x0 (d14152 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b24 : v 24 := u6x0 (d14214 v h) (neg2 b18) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b213 : v 213 := u6x3 (d9856 v h) b80 (neg2 b57) b7 b212 b214
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b218 : v 218 := u6x2 (d9860 v h) b80 (neg2 b72) b219 b8 b217
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b94 : v 94 := u2x1 h.g12.c1078 (neg2 b218)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b31 : ¬ v 31 := u4x3 h.g2.c213 (neg2 b6) (neg2 b14) (neg2 b27)
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  have b443 : ¬ v 443 := u5x0 (d5499 v h) (neg2 b381) (neg2 b376) (neg2 b13) (neg2 b2)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b327 : ¬ v 327 := u3x0 h.g19.c1695 (neg2 b94) b25
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b543 : ¬ v 543 := u3x0 h.g31.c2712 (neg2 b376) b4
  have b619 : ¬ v 619 := u4x0 (d11461 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b324 : ¬ v 324 := u2x0 h.g19.c1665 (neg2 b62)
  have b318 : ¬ v 318 := u2x0 h.g18.c1610 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b5 : ¬ v 5 := u4x0 (d13879 v h) (neg2 b6) (neg2 b17) (neg2 b69)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b63 : v 63 := u7x0 (d13534 v h) b33 b9 b540 b373 b1 (neg2 b84)
  have b29 : v 29 := u3x2 h.g27.c2430 (neg2 b476) (neg2 b63)
  have b508 : v 508 := u10x2 (d13573 v h) b411 (neg2 b63) b8 b10 (neg2 b62) b543 b507 b4 (neg2 b85)
  have b32 : ¬ v 32 := u4x3 h.g4.c333 (neg2 b21) (neg2 b24) (neg2 b29)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b36 : v 36 := u3x2 h.g29.c2556 (neg2 b508) (neg2 b62)
  have b119 : ¬ v 119 := u2x0 h.g8.c683 b32
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b321 : ¬ v 321 := u3x0 h.g18.c1640 (neg2 b94) b32
  have b253 : v 253 := u10x1 (d14145 v h) (neg2 b3) b8 (neg2 b24) b81 (neg2 b29) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b40 : ¬ v 40 := u4x3 h.g4.c358 (neg2 b20) (neg2 b24) (neg2 b36)
  have b620 : ¬ v 620 := u2x0 h.g39.c3518 b66
  have b317 : ¬ v 317 := u11x0 (d12671 v h) b321 b543 b373 b16 b544 (neg2 b17) (neg2 b137) (neg2 b18) b318 (neg2 b69)
  have b95 : v 95 := u2x1 h.g14.c1216 (neg2 b253)
  have b124 : ¬ v 124 := u2x0 h.g8.c697 b40
  have b104 : ¬ v 104 := u4x1 (d10287 v h) b317 b620 b619
  have b102 : ¬ v 102 := u16x12 (d14096 v h) b540 (neg2 b94) b15 b1 (neg2 b137) (neg2 b95) b16 b59 (neg2 b508) b543 b544 (neg2 b18) (neg2 b476) (neg2 b17) (neg2 b69)
  have b328 : ¬ v 328 := u2x0 h.g19.c1698 b104
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b444 : v 444 := u5x1 (d10492 v h) b443 (neg2 b243) (neg2 b508) (neg2 b173)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b58 : ¬ v 58 := u13x0 (d14182 v h) b328 b327 (neg2 b29) b9 b59 b1 (neg2 b137) (neg2 b27) (neg2 b61) b324 b5 (neg2 b69)
  have b117 : v 117 := u6x3 (d9793 v h) b58 (neg2 b74) b119 b25 b118
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b30 : v 30 := u2x1 h.g7.c677 (neg2 b117)
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  exact u4x4 h.g5.c436 (neg2 b27) (neg2 b30) (neg2 b35) (neg2 b38)

theorem d14216 (v : Nat → Prop) (h : Inputs v) : ¬ v 137 ∨ v 411 ∨ ¬ v 3 ∨ ¬ v 35 ∨ ¬ v 18 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b24 : v 24 := u6x0 (d14214 v h) (neg2 b18) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b476 : v 476 := u5x0 (d14093 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b20 : v 20 := u5x0 (d14152 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b543 : ¬ v 543 := u3x0 h.g31.c2712 (neg2 b376) b4
  have b318 : ¬ v 318 := u2x0 h.g18.c1610 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b5 : ¬ v 5 := u4x0 (d13879 v h) (neg2 b6) (neg2 b17) (neg2 b69)
  have b70 : ¬ v 70 := u2x0 (d9093 v h) b5
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b2 : v 2 := u3x2 h.g8.c761 (neg2 b137) (neg2 b84)
  have b87 : ¬ v 87 := u5x0 (d6976 v h) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b18)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b218 : v 218 := u6x2 (d9860 v h) b80 (neg2 b72) b219 b8 b217
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b94 : v 94 := u2x1 h.g12.c1078 (neg2 b218)
  have b213 : v 213 := u6x3 (d9856 v h) b80 (neg2 b57) b7 b212 b214
  have b39 : ¬ v 39 := u4x3 h.g2.c241 (neg2 b6) (neg2 b14) (neg2 b35)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  have b228 : ¬ v 228 := u2x0 h.g12.c1108 b39
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b279 : ¬ v 279 := u3x0 h.g15.c1323 (neg2 b94) b25
  have b327 : ¬ v 327 := u3x0 h.g19.c1695 (neg2 b94) b25
  have b21 : ¬ v 21 := u10x0 (d14215 v h) (neg2 b137) b411 (neg2 b3) (neg2 b35) (neg2 b18) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b36 : v 36 := u6x2 (d9868 v h) b80 (neg2 b75) b229 b227 b228
  have b81 : ¬ v 81 := u10x2 (d10540 v h) b7 b280 (neg2 b62) b1 b70 b328 b279 b33 b327
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b40 : ¬ v 40 := u4x3 h.g4.c358 (neg2 b20) (neg2 b24) (neg2 b36)
  have b63 : v 63 := u13x0 (d13907 v h) (neg2 b85) (neg2 b14) b1 (neg2 b13) b34 (neg2 b62) b4 (neg2 b18) b8 b33 (neg2 b17) (neg2 b69)
  have b29 : v 29 := u3x2 h.g27.c2430 (neg2 b476) (neg2 b63)
  have b37 : ¬ v 37 := u4x3 h.g5.c435 (neg2 b27) (neg2 b29) (neg2 b35)
  have b10 : ¬ v 10 := u4x1 h.g2.c211 (neg2 b6) (neg2 b27) (neg2 b29)
  have b253 : v 253 := u10x0 (d14094 v h) b81 b21 (neg2 b3) b8 (neg2 b29) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b612 : ¬ v 612 := u3x0 h.g39.c3441 (neg2 b63) b37
  have b508 : v 508 := u10x2 (d13573 v h) b411 (neg2 b63) b8 b10 (neg2 b62) b543 b507 b4 (neg2 b85)
  have b95 : v 95 := u2x1 h.g14.c1216 (neg2 b253)
  exact u17x17 (d14095 v h) b40 b540 b15 b1 (neg2 b137) (neg2 b95) b16 b59 b612 (neg2 b508) b543 b544 (neg2 b18) (neg2 b102) b318 (neg2 b17) (neg2 b69)

theorem d14217 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 35 ∨ ¬ v 378 ∨ ¬ v 18 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b24 : v 24 := u6x0 (d14214 v h) (neg2 b18) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b20 : v 20 := u5x0 (d14152 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b476 : v 476 := u5x0 (d14093 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b5 : ¬ v 5 := u4x0 (d13879 v h) (neg2 b6) (neg2 b17) (neg2 b69)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b137 : ¬ v 137 := u9x0 (d14216 v h) b411 (neg2 b3) (neg2 b35) (neg2 b18) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b218 : ¬ v 218 := u2x0 h.g12.c1079 (neg2 b92)
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b208 : ¬ v 208 := u3x0 h.g12.c1045 (neg2 b92) b8
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b217 : v 217 := u6x5 (d9860 v h) b80 (neg2 b72) b218 b219 b8
  have b29 : v 29 := u4x2 (d10535 v h) b208 (neg2 b138) b207
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b12 : v 12 := u2x1 h.g12.c1077 (neg2 b217)
  have b81 : v 81 := u10x4 (d14145 v h) (neg2 b3) b253 b8 (neg2 b24) (neg2 b29) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b38 : ¬ v 38 := u4x3 h.g2.c240 (neg2 b6) (neg2 b12) (neg2 b35)
  have b122 : v 122 := u6x5 (d9797 v h) (neg2 b81) (neg2 b75) b124 b33 b123
  exact u2x2 h.g8.c691 (neg2 b122) b38

theorem d14218 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ v 4 ∨ v 26 ∨ v 34 ∨ ¬ v 101 ∨ v 328 ∨ v 280 ∨ v 333 ∨ v 3 ∨ ¬ v 35 ∨ ¬ v 18 ∨ ¬ v 62 ∨ v 5 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b279 : ¬ v 279 := u3x0 h.g15.c1321 (neg2 b92) b3
  have b327 : ¬ v 327 := u3x0 h.g19.c1693 (neg2 b92) b3
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b444 : ¬ v 444 := u4x0 (d13658 v h) (neg2 b138) b411 b60
  have b443 : ¬ v 443 := u3x1 (d10454 v h) b411 (neg2 b138)
  have b285 : ¬ v 285 := u3x0 (d12426 v h) (neg2 b138) (neg2 b173)
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  have b339 : ¬ v 339 := u4x0 (d11567 v h) (neg2 b138) (neg2 b173) (neg2 b18)
  have b157 : ¬ v 157 := u2x0 h.g9.c827 b85
  have b152 : ¬ v 152 := u2x0 h.g9.c813 b85
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b27 : v 27 := u10x0 (d14193 v h) (neg2 b58) (neg2 b101) b444 b443 b339 b291 (neg2 b62) b5 (neg2 b84)
  have b78 : v 78 := u10x0 (d14173 v h) b152 b157 b154 b159 b34 b26 (neg2 b27) (neg2 b35) (neg2 b62)
  have b277 : ¬ v 277 := u3x0 h.g15.c1307 (neg2 b78) b3
  have b325 : ¬ v 325 := u3x0 h.g19.c1679 (neg2 b78) b3
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b1 : v 1 := u10x0 (d14202 v h) b325 b277 (neg2 b58) b328 b280 b279 b327 (neg2 b62) (neg2 b84)
  have b2 : v 2 := u10x3 (d14117 v h) b26 b331 b283 b333 b285 b411 (neg2 b101) (neg2 b62) (neg2 b69)
  exact u4x4 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17) (neg2 b18)

theorem d14219 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ v 3 ∨ ¬ v 35 ∨ ¬ v 18 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b443 : ¬ v 443 := u3x1 (d10454 v h) b411 (neg2 b138)
  have b476 : v 476 := u5x0 (d14093 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b444 : ¬ v 444 := u4x0 (d13658 v h) (neg2 b138) b411 b60
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b8 : ¬ v 8 := u4x1 h.g2.c238 (neg2 b6) (neg2 b35) (neg2 b36)
  have b20 : v 20 := u5x0 (d14152 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b29 : v 29 := u4x2 (d10535 v h) b208 (neg2 b138) b207
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b218 : ¬ v 218 := u2x0 h.g12.c1079 (neg2 b92)
  have b333 : ¬ v 333 := u3x0 (d11516 v h) (neg2 b6) (neg2 b138)
  have b24 : v 24 := u6x0 (d14214 v h) (neg2 b18) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b5 : ¬ v 5 := u4x0 (d13879 v h) (neg2 b6) (neg2 b17) (neg2 b69)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b108 : ¬ v 108 := u2x0 h.g7.c650 b91
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b219 : v 219 := u6x3 (d9860 v h) b80 (neg2 b72) b218 b8 b217
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b4 : ¬ v 4 := u4x0 h.g2.c181 (neg2 b16) (neg2 b18) (neg2 b24)
  have b58 : ¬ v 58 := u15x0 (d14218 v h) b4 b26 b34 (neg2 b101) b328 b280 b333 b3 (neg2 b35) (neg2 b18) (neg2 b62) b5 (neg2 b17) (neg2 b69)
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b12 : ¬ v 12 := u4x1 h.g2.c240 (neg2 b6) (neg2 b35) (neg2 b38)
  have b107 : ¬ v 107 := u2x0 h.g7.c649 b12
  have b109 : v 109 := u6x2 (d9784 v h) b58 (neg2 b72) b108 b3 b107
  have b98 : v 98 := u2x1 h.g7.c653 (neg2 b109)
  have b9 : v 9 := u5x1 (d10004 v h) (neg2 b98) b243 b242 b241
  have b7 : v 7 := u5x1 (d10323 v h) (neg2 b98) b208 b207 b206
  exact u4x4 h.g0.c47 (neg2 b7) (neg2 b9) (neg2 b20) (neg2 b21)

theorem d14220 (v : Nat → Prop) (h : Inputs v) : v 1 ∨ ¬ v 58 ∨ v 328 ∨ v 280 ∨ v 279 ∨ v 327 ∨ ¬ v 62 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : ¬ v 1 := fun z => rejected (Or.inl z)
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b279 : ¬ v 279 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b327 : ¬ v 327 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  exact u10x10 (d14202 v h) b1 b325 b277 (neg2 b58) b328 b280 b279 b327 (neg2 b62) (neg2 b84)

theorem d14221 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ v 334 ∨ v 286 ∨ v 328 ∨ v 280 ∨ v 279 ∨ v 327 ∨ v 333 ∨ v 285 ∨ v 411 ∨ ¬ v 18 ∨ ¬ v 62 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b334 : ¬ v 334 := fun z => rejected (Or.inr (Or.inl z))
  have b286 : ¬ v 286 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b279 : ¬ v 279 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b327 : ¬ v 327 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b285 : ¬ v 285 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b330 : ¬ v 330 := u2x0 h.g19.c1710 (neg2 b62)
  have b282 : ¬ v 282 := u2x0 h.g15.c1338 (neg2 b62)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b1 : v 1 := u8x0 (d14220 v h) (neg2 b58) b328 b280 b279 b327 (neg2 b62) (neg2 b84)
  have b2 : ¬ v 2 := u4x1 h.g0.c29 (neg2 b1) (neg2 b17) (neg2 b18)
  have b283 : ¬ v 283 := u3x0 h.g15.c1351 (neg2 b58) b2
  have b331 : ¬ v 331 := u3x0 h.g19.c1723 (neg2 b58) b2
  have b281 : ¬ v 281 := u7x2 (d10017 v h) (neg2 b84) b2 b286 b283 b282 b285
  have b329 : ¬ v 329 := u7x4 (d10073 v h) (neg2 b84) b2 b334 b331 b333 b330
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  exact u4x4 (d10417 v h) b60 b414 b413 b411

theorem d14222 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 378 ∨ ¬ v 18 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b539 : ¬ v 539 := u4x0 (d11399 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b20 : v 20 := u5x0 (d14152 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b476 : v 476 := u5x0 (d14093 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b5 : ¬ v 5 := u4x0 (d13879 v h) (neg2 b6) (neg2 b17) (neg2 b69)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b108 : ¬ v 108 := u2x0 h.g7.c650 b91
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b3 : ¬ v 3 := u8x0 (d14217 v h) (neg2 b35) (neg2 b378) (neg2 b18) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b339 : ¬ v 339 := u4x0 (d11567 v h) (neg2 b138) (neg2 b173) (neg2 b18)
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  have b285 : ¬ v 285 := u3x0 (d12426 v h) (neg2 b138) (neg2 b173)
  have b333 : ¬ v 333 := u3x0 (d11516 v h) (neg2 b6) (neg2 b138)
  have b443 : ¬ v 443 := u3x1 (d10454 v h) b411 (neg2 b138)
  have b444 : ¬ v 444 := u4x0 (d13658 v h) (neg2 b138) b411 b60
  have b327 : ¬ v 327 := u3x0 h.g19.c1693 (neg2 b92) b3
  have b279 : ¬ v 279 := u3x0 h.g15.c1321 (neg2 b92) b3
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x2 (d10535 v h) b208 (neg2 b138) b207
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b19 : ¬ v 19 := u4x0 h.g4.c350 (neg2 b20) (neg2 b35) (neg2 b36)
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b21 : ¬ v 21 := u8x0 (d14219 v h) b3 (neg2 b35) (neg2 b18) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b63 : v 63 := u9x2 (d13809 v h) (neg2 b36) b444 b443 b21 (neg2 b18) (neg2 b20) (neg2 b17) (neg2 b376)
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  have b58 : ¬ v 58 := u14x0 (d14221 v h) b334 b286 b328 b280 b279 b327 b333 b285 b411 (neg2 b18) (neg2 b62) (neg2 b17) (neg2 b69)
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b12 : ¬ v 12 := u4x1 h.g2.c240 (neg2 b6) (neg2 b35) (neg2 b38)
  have b107 : ¬ v 107 := u2x0 h.g7.c649 b12
  have b109 : v 109 := u6x2 (d9784 v h) b58 (neg2 b72) b108 b3 b107
  have b98 : v 98 := u2x1 h.g7.c653 (neg2 b109)
  have b292 : ¬ v 292 := u3x0 h.g16.c1417 (neg2 b98) b5
  have b340 : ¬ v 340 := u3x0 h.g20.c1789 (neg2 b98) b5
  have b7 : v 7 := u5x1 (d10323 v h) (neg2 b98) b208 b207 b206
  have b79 : ¬ v 79 := u11x0 (d14112 v h) b340 b292 b339 b291 b19 b443 b444 (neg2 b62) b5 (neg2 b84)
  have b508 : v 508 := u14x7 (d14083 v h) b21 b444 b443 b19 (neg2 b20) b340 b292 (neg2 b36) (neg2 b18) b507 b5 (neg2 b17) (neg2 b69)
  have b61 : ¬ v 61 := u11x0 (d14075 v h) b336 b288 b444 b291 b339 b443 b340 b292 b5 (neg2 b84)
  have b2 : ¬ v 2 := u4x0 h.g0.c37 (neg2 b7) (neg2 b18) (neg2 b20)
  have b1 : ¬ v 1 := u4x0 h.g0.c31 (neg2 b7) (neg2 b17) (neg2 b20)
  have b178 : v 178 := u6x5 (d9832 v h) b79 (neg2 b57) b179 b177 b5
  have b59 : ¬ v 59 := u3x1 h.g29.c2553 (neg2 b508) b33
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b540 : v 540 := u7x2 (d14106 v h) b1 b2 b59 b411 b539 (neg2 b69)
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b547 : ¬ v 547 := u3x0 h.g31.c2754 (neg2 b377) b19
  have b64 : v 64 := u2x1 h.g31.c2677 (neg2 b540)
  have b27 : v 27 := u15x3 (d14113 v h) (neg2 b540) (neg2 b13) b79 (neg2 b35) (neg2 b508) (neg2 b92) b3 b547 (neg2 b29) b189 b548 (neg2 b476) b108 (neg2 b6)
  exact u5x5 (d14115 v h) (neg2 b64) (neg2 b27) (neg2 b35) (neg2 b508) (neg2 b476)

theorem d14224 (v : Nat → Prop) (h : Inputs v) : v 138 ∨ ¬ v 3 ∨ v 95 ∨ ¬ v 18 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b138 : ¬ v 138 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b24 : v 24 := u6x0 (d14214 v h) (neg2 b18) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b20 : v 20 := u5x0 (d14152 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b476 : v 476 := u5x0 (d14093 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b5 : ¬ v 5 := u4x0 (d13879 v h) (neg2 b6) (neg2 b17) (neg2 b69)
  have b70 : ¬ v 70 := u2x0 (d9093 v h) b5
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b218 : v 218 := u6x2 (d9860 v h) b80 (neg2 b72) b219 b8 b217
  have b213 : v 213 := u6x3 (d9856 v h) b80 (neg2 b57) b7 b212 b214
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b94 : v 94 := u2x1 h.g12.c1078 (neg2 b218)
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b279 : ¬ v 279 := u3x0 h.g15.c1323 (neg2 b94) b25
  have b327 : ¬ v 327 := u3x0 h.g19.c1695 (neg2 b94) b25
  have b81 : ¬ v 81 := u10x2 (d10540 v h) b7 b280 (neg2 b62) b1 b70 b328 b279 b33 b327
  have b10 : v 10 := u6x3 (d9884 v h) b81 (neg2 b72) b254 b252 b253
  have b9 : v 9 := u6x4 (d9880 v h) b81 (neg2 b57) b248 b249 b247
  exact u4x4 h.g0.c24 (neg2 b9) (neg2 b13) (neg2 b10) (neg2 b14)

theorem d14225 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 378 ∨ ¬ v 18 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b35 : ¬ v 35 := u7x0 (d14222 v h) (neg2 b378) (neg2 b18) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b24 : v 24 := u6x0 (d14214 v h) (neg2 b18) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b20 : v 20 := u5x0 (d14152 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b476 : v 476 := u5x0 (d14093 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b5 : ¬ v 5 := u4x0 (d13879 v h) (neg2 b6) (neg2 b17) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b138 : v 138 := u8x0 (d14224 v h) (neg2 b3) b95 (neg2 b18) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b443 : ¬ v 443 := u3x1 (d10454 v h) b411 (neg2 b138)
  have b444 : ¬ v 444 := u4x0 (d13658 v h) (neg2 b138) b411 b60
  have b208 : ¬ v 208 := u3x0 h.g12.c1045 (neg2 b92) b8
  have b81 : ¬ v 81 := u10x0 (d14132 v h) b35 b339 b291 b443 (neg2 b102) b444 (neg2 b62) b5 (neg2 b84)
  have b29 : v 29 := u4x2 (d10535 v h) b208 (neg2 b138) b207
  exact u10x10 (d14145 v h) (neg2 b3) b253 b8 (neg2 b24) b81 (neg2 b29) b33 (neg2 b6) (neg2 b17) (neg2 b69)

theorem d14226 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 213 ∨ ¬ v 24 ∨ ¬ v 18 ∨ ¬ v 20 ∨ ¬ v 57 ∨ v 80 ∨ v 212 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inl z))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b214 : v 214 := u6x5 (d9856 v h) b80 (neg2 b57) b7 b213 b212
  exact u2x2 h.g12.c1069 (neg2 b214) b15

theorem d14227 (v : Nat → Prop) (h : Inputs v) : ¬ v 540 ∨ ¬ v 63 ∨ ¬ v 21 ∨ ¬ v 20 ∨ ¬ v 62 := by
  apply Classical.byContradiction
  intro rejected
  have b540 : v 540 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : v 7 := u3x2 h.g31.c2682 (neg2 b540) (neg2 b62)
  have b9 : v 9 := u3x2 h.g31.c2683 (neg2 b540) (neg2 b63)
  exact u4x4 h.g0.c47 (neg2 b7) (neg2 b9) (neg2 b20) (neg2 b21)

theorem d14229 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 29 ∨ v 81 ∨ ¬ v 138 ∨ v 248 ∨ ¬ v 24 ∨ ¬ v 18 ∨ ¬ v 20 ∨ ¬ v 57 ∨ v 80 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b248 : ¬ v 248 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b213 : v 213 := u8x1 (d14226 v h) (neg2 b2) (neg2 b24) (neg2 b18) (neg2 b20) (neg2 b57) b80 b212
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b94 : v 94 := u2x1 h.g12.c1064 (neg2 b213)
  have b9 : v 9 := u6x4 (d9880 v h) b81 (neg2 b57) b248 b249 b247
  have b26 : v 26 := u3x2 h.g9.c770 (neg2 b138) (neg2 b94)
  exact u4x4 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b26) (neg2 b29)

theorem d14230 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ v 40 ∨ ¬ v 377 ∨ v 444 ∨ v 443 ∨ ¬ v 102 ∨ v 35 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b508 : ¬ v 508 := u3x0 h.g29.c2553 (neg2 b59) b33
  have b612 : ¬ v 612 := u3x0 h.g39.c3437 (neg2 b59) b33
  exact u8x8 (d4989 v h) (neg2 b102) b35 b40 b612 b508 b443 (neg2 b377) b444

theorem d14231 (v : Nat → Prop) (h : Inputs v) : v 1 ∨ v 144 ∨ v 59 ∨ v 2 ∨ v 34 ∨ ¬ v 36 ∨ v 3 ∨ v 328 ∨ v 280 ∨ v 159 ∨ v 539 ∨ ¬ v 62 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : ¬ v 1 := fun z => rejected (Or.inl z)
  have b144 : ¬ v 144 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b279 : ¬ v 279 := u3x0 h.g15.c1321 (neg2 b92) b3
  have b327 : ¬ v 327 := u3x0 h.g19.c1693 (neg2 b92) b3
  have b157 : ¬ v 157 := u2x0 h.g9.c827 b85
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b324 : ¬ v 324 := u2x0 h.g19.c1665 (neg2 b62)
  have b276 : ¬ v 276 := u2x0 h.g14.c1293 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b540 : v 540 := u7x2 (d14106 v h) b1 b2 b59 b411 b539 (neg2 b69)
  have b7 : v 7 := u3x2 h.g31.c2682 (neg2 b540) (neg2 b62)
  have b78 : v 78 := u11x0 (d13958 v h) (neg2 b75) (neg2 b57) b2 b34 (neg2 b7) b159 b144 (neg2 b36) b157 b142
  have b277 : ¬ v 277 := u3x0 h.g15.c1307 (neg2 b78) b3
  have b325 : ¬ v 325 := u3x0 h.g19.c1679 (neg2 b78) b3
  have b275 : ¬ v 275 := u7x6 (d10008 v h) (neg2 b84) b1 b280 b277 b276 b279
  have b323 : ¬ v 323 := u7x6 (d10064 v h) (neg2 b84) b1 b328 b325 b324 b327
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  exact u5x5 (d10307 v h) (neg2 b376) b2 b374 b375 b373

theorem d14232 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ v 373 ∨ v 2 ∨ v 119 ∨ ¬ v 29 ∨ v 58 ∨ v 81 ∨ v 3 ∨ v 248 ∨ ¬ v 24 ∨ v 539 ∨ ¬ v 20 ∨ ¬ v 62 ∨ v 118 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b248 : ¬ v 248 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b7 : ¬ v 7 := u4x1 h.g0.c31 (neg2 b1) (neg2 b17) (neg2 b20)
  have b15 : ¬ v 15 := u4x1 h.g0.c35 (neg2 b1) (neg2 b17) (neg2 b24)
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b11 : v 11 := u7x0 (d13696 v h) b3 b2 b540 b373 b539 (neg2 b69)
  have b9 : v 9 := u6x4 (d9880 v h) b81 (neg2 b57) b248 b249 b247
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b25 : ¬ v 25 := u4x2 h.g0.c60 (neg2 b1) (neg2 b9) (neg2 b29)
  have b117 : ¬ v 117 := u2x0 h.g7.c677 b30
  exact u6x6 (d9793 v h) b58 (neg2 b74) b119 b117 b25 b118

theorem d14233 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ ¬ v 18 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b24 : v 24 := u6x0 (d14214 v h) (neg2 b18) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b539 : ¬ v 539 := u4x0 (d11399 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b20 : v 20 := u5x0 (d14152 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b476 : v 476 := u5x0 (d14093 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b5 : ¬ v 5 := u4x0 (d13879 v h) (neg2 b6) (neg2 b17) (neg2 b69)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b35 : ¬ v 35 := u7x0 (d14222 v h) (neg2 b378) (neg2 b18) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b3 : ¬ v 3 := u7x0 (d14225 v h) (neg2 b378) (neg2 b18) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b339 : ¬ v 339 := u4x0 (d11567 v h) (neg2 b138) (neg2 b173) (neg2 b18)
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  have b443 : ¬ v 443 := u3x1 (d10454 v h) b411 (neg2 b138)
  have b444 : ¬ v 444 := u4x0 (d13658 v h) (neg2 b138) b411 b60
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b81 : ¬ v 81 := u10x0 (d14132 v h) b35 b339 b291 b443 (neg2 b102) b444 (neg2 b62) b5 (neg2 b84)
  have b61 : ¬ v 61 := u11x0 (d14075 v h) b336 b288 b444 b291 b339 b443 b340 b292 b5 (neg2 b84)
  have b58 : ¬ v 58 := u10x0 (d14155 v h) b444 b443 b339 b291 (neg2 b102) b35 (neg2 b62) b5 (neg2 b84)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x2 (d10535 v h) b208 (neg2 b138) b207
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b40 : ¬ v 40 := u4x3 h.g4.c358 (neg2 b20) (neg2 b24) (neg2 b36)
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b2 : ¬ v 2 := u11x0 (d14229 v h) (neg2 b29) b81 (neg2 b138) b248 (neg2 b24) (neg2 b18) (neg2 b20) (neg2 b57) b80 (neg2 b84)
  have b59 : ¬ v 59 := u8x0 (d14230 v h) b40 (neg2 b377) b444 b443 (neg2 b102) b35 b33
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b1 : ¬ v 1 := u16x0 (d14232 v h) b373 b2 b119 (neg2 b29) b58 b81 b3 b248 (neg2 b24) b539 (neg2 b20) (neg2 b62) b118 (neg2 b17) (neg2 b69)
  have b540 : v 540 := u7x2 (d14106 v h) b1 b2 b59 b411 b539 (neg2 b69)
  have b144 : v 144 := u13x1 (d14231 v h) b1 b59 b2 b34 (neg2 b36) b3 b328 b280 b159 b539 (neg2 b62) (neg2 b69)
  have b7 : v 7 := u3x2 h.g31.c2682 (neg2 b540) (neg2 b62)
  have b15 : v 15 := u2x1 h.g9.c793 (neg2 b144)
  exact u4x4 h.g0.c50 (neg2 b7) (neg2 b15) (neg2 b20) (neg2 b24)

theorem d14234 (v : Nat → Prop) (h : Inputs v) : v 138 ∨ ¬ v 3 ∨ ¬ v 35 ∨ ¬ v 18 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b138 : ¬ v 138 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b24 : v 24 := u6x0 (d14214 v h) (neg2 b18) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b20 : v 20 := u5x0 (d14152 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b378 : ¬ v 378 := u6x0 (d14233 v h) (neg2 b18) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b319 : ¬ v 319 := u2x0 h.g18.c1621 b82
  have b81 : ¬ v 81 := u2x1 h.g27.c2406 b378
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b476 : v 476 := u5x0 (d14093 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b5 : ¬ v 5 := u4x0 (d13879 v h) (neg2 b6) (neg2 b17) (neg2 b69)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b95 : v 95 := u8x2 (d14224 v h) b138 (neg2 b3) (neg2 b18) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b411 : v 411 := u9x1 (d14216 v h) (neg2 b137) (neg2 b3) (neg2 b35) (neg2 b18) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b213 : v 213 := u8x1 (d14226 v h) (neg2 b2) (neg2 b24) (neg2 b18) (neg2 b20) (neg2 b57) b80 b212
  have b36 : v 36 := u3x0 (d10756 v h) (neg2 b95) (neg2 b173)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b373 : ¬ v 373 := u4x2 h.g40.c3559 (neg2 b69) (neg2 b137) (neg2 b411)
  have b375 : ¬ v 375 := u4x2 h.g40.c3561 (neg2 b69) (neg2 b137) (neg2 b411)
  have b374 : ¬ v 374 := u4x2 h.g40.c3560 (neg2 b69) (neg2 b137) (neg2 b411)
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b40 : ¬ v 40 := u4x3 h.g4.c358 (neg2 b20) (neg2 b24) (neg2 b36)
  have b218 : v 218 := u6x2 (d9860 v h) b80 (neg2 b72) b219 b8 b217
  have b208 : v 208 := u11x6 (d14147 v h) (neg2 b3) b217 b8 (neg2 b24) b81 b58 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b377 : ¬ v 377 := u5x1 (d10304 v h) b5 b374 b375 b373
  have b369 : ¬ v 369 := u3x0 h.g22.c2013 (neg2 b95) b40
  have b321 : ¬ v 321 := u3x0 h.g18.c1641 (neg2 b95) b40
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b443 : ¬ v 443 := u2x0 h.g26.c2284 b377
  have b21 : ¬ v 21 := u15x3 (d14210 v h) (neg2 b137) (neg2 b35) b367 b319 b58 b369 b321 (neg2 b18) (neg2 b20) (neg2 b476) b33 b91 (neg2 b17) (neg2 b69)
  have b63 : v 63 := u13x0 (d13907 v h) (neg2 b85) (neg2 b14) b1 (neg2 b13) b34 (neg2 b62) b4 (neg2 b18) b8 b33 (neg2 b17) (neg2 b69)
  have b444 : v 444 := u5x3 (d7213 v h) (neg2 b476) b443 (neg2 b208) (neg2 b173)
  exact u3x3 h.g26.c2304 (neg2 b444) (neg2 b63) b21

theorem d14235 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 35 ∨ ¬ v 18 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b378 : ¬ v 378 := u6x0 (d14233 v h) (neg2 b18) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b81 : ¬ v 81 := u2x1 h.g27.c2406 b378
  have b24 : v 24 := u6x0 (d14214 v h) (neg2 b18) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b20 : v 20 := u5x0 (d14152 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b138 : v 138 := u8x0 (d14234 v h) (neg2 b3) (neg2 b35) (neg2 b18) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b208 : ¬ v 208 := u3x0 h.g12.c1045 (neg2 b92) b8
  have b29 : ¬ v 29 := u10x5 (d14145 v h) (neg2 b3) b253 b8 (neg2 b24) b81 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  exact u4x4 (d10535 v h) b208 (neg2 b138) b29 b207

theorem d14236 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 18 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b378 : ¬ v 378 := u6x0 (d14233 v h) (neg2 b18) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b79 : ¬ v 79 := u2x1 h.g27.c2404 b378
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b78 : ¬ v 78 := u2x1 h.g27.c2403 b378
  have b20 : v 20 := u5x0 (d14152 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b476 : v 476 := u5x0 (d14093 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b5 : ¬ v 5 := u4x0 (d13879 v h) (neg2 b6) (neg2 b17) (neg2 b69)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b108 : ¬ v 108 := u2x0 h.g7.c650 b91
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b3 : ¬ v 3 := u7x0 (d14235 v h) (neg2 b35) (neg2 b18) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b21 : ¬ v 21 := u8x0 (d14219 v h) b3 (neg2 b35) (neg2 b18) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b157 : ¬ v 157 := u2x0 h.g9.c827 b85
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b443 : ¬ v 443 := u3x1 (d10454 v h) b411 (neg2 b138)
  have b444 : ¬ v 444 := u4x0 (d13658 v h) (neg2 b138) b411 b60
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b178 : v 178 := u6x5 (d9832 v h) b79 (neg2 b57) b179 b177 b5
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b12 : ¬ v 12 := u4x1 h.g2.c240 (neg2 b6) (neg2 b35) (neg2 b38)
  have b158 : v 158 := u6x2 (d9820 v h) b78 (neg2 b75) b159 b157 b34
  have b107 : ¬ v 107 := u2x0 h.g7.c649 b12
  have b39 : v 39 := u2x1 h.g9.c832 (neg2 b158)
  have b109 : v 109 := u6x2 (d9784 v h) b58 (neg2 b72) b108 b3 b107
  have b7 : ¬ v 7 := u4x0 h.g1.c105 (neg2 b13) (neg2 b36) (neg2 b39)
  have b98 : v 98 := u2x1 h.g7.c653 (neg2 b109)
  exact u5x5 (d10323 v h) (neg2 b98) b7 b208 b207 b206

theorem d14237 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 18 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b35 : ¬ v 35 := u6x0 (d14236 v h) (neg2 b18) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b378 : ¬ v 378 := u6x0 (d14233 v h) (neg2 b18) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b81 : ¬ v 81 := u2x1 h.g27.c2406 b378
  have b24 : v 24 := u6x0 (d14214 v h) (neg2 b18) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b20 : v 20 := u5x0 (d14152 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b138 : v 138 := u8x0 (d14224 v h) (neg2 b3) b95 (neg2 b18) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b29 : ¬ v 29 := u10x5 (d14145 v h) (neg2 b3) b253 b8 (neg2 b24) b81 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b208 : v 208 := u4x0 (d10535 v h) (neg2 b138) b29 b207
  exact u3x3 h.g12.c1045 (neg2 b208) (neg2 b92) b8

theorem d14238 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b476 : v 476 := u5x0 (d14093 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b5 : ¬ v 5 := u4x0 (d13879 v h) (neg2 b6) (neg2 b17) (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b378 : ¬ v 378 := u6x0 (d14233 v h) (neg2 b18) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b35 : ¬ v 35 := u6x0 (d14236 v h) (neg2 b18) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b3 : ¬ v 3 := u6x0 (d14237 v h) (neg2 b18) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b339 : ¬ v 339 := u4x0 (d11567 v h) (neg2 b138) (neg2 b173) (neg2 b18)
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  have b443 : ¬ v 443 := u3x1 (d10454 v h) b411 (neg2 b138)
  have b444 : ¬ v 444 := u4x0 (d13658 v h) (neg2 b138) b411 b60
  exact u12x12 (d14086 v h) b35 (neg2 b102) b444 b443 b339 b291 b337 b289 b336 b288 b5 (neg2 b84)

theorem d14239 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 16 ∨ v 273 ∨ ¬ v 29 ∨ v 81 ∨ ¬ v 27 ∨ ¬ v 77 ∨ v 272 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b273 : ¬ v 273 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b272 : ¬ v 272 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b53 : ¬ v 53 := u4x3 h.g5.c491 (neg2 b27) (neg2 b29) (neg2 b51)
  have b56 : ¬ v 56 := u4x3 h.g3.c298 (neg2 b6) (neg2 b16) (neg2 b51)
  have b274 : v 274 := u6x5 (d9900 v h) b81 (neg2 b77) b273 b272 b53
  exact u2x2 h.g14.c1277 (neg2 b274) b56

theorem d14240 (v : Nat → Prop) (h : Inputs v) : v 95 ∨ ¬ v 377 ∨ ¬ v 29 ∨ v 10 ∨ v 81 ∨ ¬ v 27 ∨ ¬ v 61 ∨ ¬ v 77 ∨ ¬ v 72 ∨ ¬ v 76 ∨ v 272 ∨ v 267 ∨ v 252 ∨ v 5 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : ¬ v 95 := fun z => rejected (Or.inl z)
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b272 : ¬ v 272 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b267 : ¬ v 267 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b268 : ¬ v 268 := u2x0 h.g14.c1258 b95
  have b273 : ¬ v 273 := u2x0 h.g14.c1272 b95
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b51 : ¬ v 51 := u9x0 (d14239 v h) (neg2 b16) b273 (neg2 b29) b81 (neg2 b27) (neg2 b77) b272 (neg2 b6)
  have b390 : ¬ v 390 := u2x0 h.g23.c2092 b51
  have b389 : v 389 := u5x4 (d9717 v h) (neg2 b61) (neg2 b377) b390 b5
  have b43 : v 43 := u2x1 h.g23.c2089 (neg2 b389)
  have b45 : ¬ v 45 := u4x3 h.g5.c463 (neg2 b27) (neg2 b29) (neg2 b43)
  have b48 : ¬ v 48 := u4x3 h.g3.c270 (neg2 b6) (neg2 b16) (neg2 b43)
  have b269 : v 269 := u6x5 (d9896 v h) b81 (neg2 b76) b268 b267 b45
  exact u2x2 h.g14.c1263 (neg2 b269) b48

theorem d14241 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ v 1 ∨ ¬ v 29 ∨ v 10 ∨ v 81 ∨ ¬ v 27 ∨ ¬ v 61 ∨ ¬ v 102 ∨ ¬ v 62 ∨ v 272 ∨ v 267 ∨ v 252 ∨ v 33 ∨ v 5 ∨ ¬ v 6 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b272 : ¬ v 272 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b267 : ¬ v 267 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b77 : v 77 := u2x0 h.g18.c1655 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b76 : v 76 := u2x0 h.g14.c1283 (neg2 b62)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b95 : v 95 := u15x0 (d14240 v h) (neg2 b377) (neg2 b29) b10 b81 (neg2 b27) (neg2 b61) (neg2 b77) (neg2 b72) (neg2 b76) b272 b267 b252 b5 (neg2 b6)
  have b279 : ¬ v 279 := u3x0 h.g15.c1324 (neg2 b95) b33
  have b327 : ¬ v 327 := u3x0 h.g19.c1696 (neg2 b95) b33
  exact u8x8 (d14220 v h) b1 (neg2 b58) b328 b280 b279 b327 (neg2 b62) (neg2 b84)

theorem d14242 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 119 ∨ v 25 ∨ ¬ v 27 ∨ v 124 ∨ ¬ v 35 ∨ ¬ v 75 ∨ ¬ v 74 ∨ v 33 ∨ v 91 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : ¬ v 58 := fun z => rejected (Or.inl z)
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b117 : v 117 := u6x3 (d9793 v h) b58 (neg2 b74) b119 b25 b118
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b30 : v 30 := u2x1 h.g7.c677 (neg2 b117)
  exact u4x4 h.g5.c436 (neg2 b27) (neg2 b30) (neg2 b35) (neg2 b38)

theorem d14243 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 158 ∨ v 4 ∨ ¬ v 36 ∨ ¬ v 102 ∨ v 149 ∨ ¬ v 85 ∨ v 333 ∨ v 285 ∨ v 18 ∨ ¬ v 20 ∨ v 330 ∨ v 282 ∨ ¬ v 75 ∨ ¬ v 73 ∨ v 148 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b285 : ¬ v 285 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b330 : ¬ v 330 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b282 : ¬ v 282 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b148 : ¬ v 148 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b78 : v 78 := u11x0 (d14007 v h) b159 b149 (neg2 b75) (neg2 b73) b34 (neg2 b36) b158 (neg2 b20) b18 b148
  have b414 : v 414 := u7x4 (d12166 v h) (neg2 b78) b286 b4 b285 (neg2 b85) b282
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  exact u7x7 (d10071 v h) b4 (neg2 b85) b334 b331 (neg2 b329) b333 b330

theorem d14244 (v : Nat → Prop) (h : Inputs v) : ¬ v 16 ∨ ¬ v 95 ∨ ¬ v 1 ∨ ¬ v 58 ∨ ¬ v 101 ∨ v 607 ∨ v 608 ∨ ¬ v 35 ∨ ¬ v 3 ∨ ¬ v 62 ∨ ¬ v 6 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b607 : ¬ v 607 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b40 : ¬ v 40 := u4x3 h.g2.c242 (neg2 b6) (neg2 b16) (neg2 b35)
  have b15 : ¬ v 15 := u4x1 h.g0.c7 (neg2 b1) (neg2 b3) (neg2 b16)
  have b367 : ¬ v 367 := u3x0 h.g22.c1995 (neg2 b58) b15
  have b319 : ¬ v 319 := u3x0 h.g18.c1623 (neg2 b58) b15
  exact u10x10 (d14116 v h) (neg2 b95) b319 b367 b15 b40 b608 b607 (neg2 b101) (neg2 b62) (neg2 b84)

theorem d14245 (v : Nat → Prop) (h : Inputs v) : v 208 ∨ v 10 ∨ v 81 ∨ v 608 ∨ v 576 ∨ ¬ v 27 ∨ ¬ v 61 ∨ ¬ v 102 ∨ ¬ v 35 ∨ v 8 ∨ ¬ v 3 ∨ v 217 ∨ v 575 ∨ v 80 ∨ ¬ v 62 ∨ v 33 ∨ v 5 ∨ ¬ v 6 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : ¬ v 208 := fun z => rejected (Or.inl z)
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b607 : ¬ v 607 := u2x0 (d8418 v h) b25
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b77 : v 77 := u2x0 h.g18.c1655 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b76 : v 76 := u2x0 h.g14.c1283 (neg2 b62)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b272 : ¬ v 272 := u2x0 h.g14.c1269 b88
  have b267 : ¬ v 267 := u2x0 h.g14.c1255 b88
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b58 : v 58 := u10x0 (d14242 v h) b119 b25 (neg2 b27) b124 (neg2 b35) (neg2 b75) (neg2 b74) b33 b91
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b1 : v 1 := u16x1 (d14241 v h) (neg2 b58) (neg2 b29) b10 b81 (neg2 b27) (neg2 b61) (neg2 b102) (neg2 b62) b272 b267 b252 b33 b5 (neg2 b6) (neg2 b84)
  have b95 : v 95 := u15x0 (d14240 v h) (neg2 b377) (neg2 b29) b10 b81 (neg2 b27) (neg2 b61) (neg2 b77) (neg2 b72) (neg2 b76) b272 b267 b252 b5 (neg2 b6)
  have b16 : ¬ v 16 := u12x0 (d14244 v h) (neg2 b95) (neg2 b1) (neg2 b58) (neg2 b101) b607 b608 (neg2 b35) (neg2 b3) (neg2 b62) (neg2 b6) (neg2 b84)
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b218 : v 218 := u6x2 (d9860 v h) b80 (neg2 b72) b219 b8 b217
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b13 : ¬ v 13 := u4x1 h.g0.c6 (neg2 b1) (neg2 b3) (neg2 b14)
  have b39 : ¬ v 39 := u4x3 h.g2.c241 (neg2 b6) (neg2 b14) (neg2 b35)
  have b313 : ¬ v 313 := u3x0 h.g18.c1577 (neg2 b58) b13
  have b361 : ¬ v 361 := u3x0 h.g22.c1949 (neg2 b58) b13
  have b364 : ¬ v 364 := u3x0 h.g22.c1975 (neg2 b102) b39
  have b316 : ¬ v 316 := u3x0 h.g18.c1603 (neg2 b102) b39
  exact u10x10 (d6587 v h) (neg2 b84) b316 b364 b313 b361 b13 b575 b576 (neg2 b61) (neg2 b93)

theorem d14246 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ ¬ v 78 ∨ v 26 ∨ v 4 ∨ ¬ v 85 ∨ v 333 ∨ v 285 ∨ v 330 ∨ v 282 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b285 : ¬ v 285 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b330 : ¬ v 330 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b282 : ¬ v 282 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b334 : ¬ v 334 := u3x0 h.g19.c1747 (neg2 b101) b26
  have b286 : ¬ v 286 := u3x0 h.g15.c1375 (neg2 b101) b26
  have b329 : ¬ v 329 := u7x4 (d10071 v h) b4 (neg2 b85) b334 b331 b333 b330
  have b414 : v 414 := u7x4 (d12166 v h) (neg2 b78) b286 b4 b285 (neg2 b85) b282
  exact u2x2 h.g24.c2190 (neg2 b414) b329

theorem d14247 (v : Nat → Prop) (h : Inputs v) : v 101 ∨ v 7 ∨ ¬ v 1 ∨ v 8 ∨ ¬ v 3 ∨ v 217 ∨ ¬ v 72 ∨ ¬ v 57 ∨ v 80 ∨ v 212 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : ¬ v 101 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b213 : v 213 := u6x3 (d9856 v h) b80 (neg2 b57) b7 b212 b214
  have b218 : v 218 := u6x2 (d9860 v h) b80 (neg2 b72) b219 b8 b217
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  exact u4x4 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3) (neg2 b14)

theorem d14248 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 29 ∨ v 158 ∨ v 153 ∨ ¬ v 21 ∨ v 81 ∨ ¬ v 61 ∨ ¬ v 102 ∨ v 149 ∨ ¬ v 35 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b476 : v 476 := u5x0 (d14093 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b18 : ¬ v 18 := u5x0 (d14238 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b20 : v 20 := u5x0 (d14152 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b330 : ¬ v 330 := u2x0 h.g19.c1710 (neg2 b62)
  have b77 : v 77 := u2x0 h.g18.c1655 (neg2 b62)
  have b282 : ¬ v 282 := u2x0 h.g15.c1338 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b76 : v 76 := u2x0 h.g14.c1283 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b272 : ¬ v 272 := u2x0 h.g14.c1269 b88
  have b267 : ¬ v 267 := u2x0 h.g14.c1255 b88
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b5 : ¬ v 5 := u4x0 (d13879 v h) (neg2 b6) (neg2 b17) (neg2 b69)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b1 : v 1 := u16x1 (d14241 v h) (neg2 b58) (neg2 b29) b10 b81 (neg2 b27) (neg2 b61) (neg2 b102) (neg2 b62) b272 b267 b252 b33 b5 (neg2 b6) (neg2 b84)
  have b95 : v 95 := u15x0 (d14240 v h) (neg2 b377) (neg2 b29) b10 b81 (neg2 b27) (neg2 b61) (neg2 b77) (neg2 b72) (neg2 b76) b272 b267 b252 b5 (neg2 b6)
  have b7 : ¬ v 7 := u4x1 h.g0.c31 (neg2 b1) (neg2 b17) (neg2 b20)
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b36 : v 36 := u3x0 (d10756 v h) (neg2 b95) (neg2 b173)
  have b34 : v 34 := u16x0 (d14243 v h) b158 b4 (neg2 b36) (neg2 b102) b149 (neg2 b85) b333 b285 b18 (neg2 b20) b330 b282 (neg2 b75) (neg2 b73) b148
  have b26 : ¬ v 26 := u4x0 h.g5.c428 (neg2 b27) (neg2 b34) (neg2 b35)
  have b101 : v 101 := u10x0 (d14247 v h) b7 (neg2 b1) b8 (neg2 b3) b217 (neg2 b72) (neg2 b57) b80 b212
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b78 : ¬ v 78 := u9x1 (d14246 v h) (neg2 b101) b26 b4 (neg2 b85) b333 b285 b330 b282
  exact u10x10 (d6592 v h) b78 (neg2 b21) b26 b149 b154 b153 (neg2 b29) (neg2 b61) b148 b18

theorem d14249 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 158 ∨ v 10 ∨ v 81 ∨ ¬ v 27 ∨ v 79 ∨ ¬ v 102 ∨ v 543 ∨ v 149 ∨ ¬ v 35 ∨ v 8 ∨ v 18 ∨ ¬ v 20 ∨ v 80 ∨ ¬ v 62 ∨ v 33 ∨ v 5 ∨ ¬ v 6 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : ¬ v 58 := fun z => rejected (Or.inl z)
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b330 : ¬ v 330 := u2x0 h.g19.c1710 (neg2 b62)
  have b282 : ¬ v 282 := u2x0 h.g15.c1338 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b119 : v 119 := u10x1 (d14242 v h) b58 b25 (neg2 b27) b124 (neg2 b35) (neg2 b75) (neg2 b74) b33 b91
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b32 : v 32 := u2x1 h.g8.c683 (neg2 b119)
  have b98 : v 98 := u2x1 h.g8.c681 (neg2 b119)
  have b101 : ¬ v 101 := u2x1 h.g8.c682 (neg2 b119)
  have b12 : ¬ v 12 := u4x1 h.g2.c240 (neg2 b6) (neg2 b35) (neg2 b38)
  have b16 : ¬ v 16 := u4x1 h.g2.c214 (neg2 b6) (neg2 b27) (neg2 b32)
  have b179 : ¬ v 179 := u2x0 h.g10.c930 (neg2 b98)
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b178 : v 178 := u6x5 (d9832 v h) b79 (neg2 b57) b179 b177 b5
  have b218 : v 218 := u6x2 (d9860 v h) b80 (neg2 b72) b219 b8 b217
  have b253 : v 253 := u6x5 (d9884 v h) b81 (neg2 b72) b254 b10 b252
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b95 : v 95 := u2x1 h.g14.c1216 (neg2 b253)
  have b4 : ¬ v 4 := u4x2 h.g0.c12 (neg2 b2) (neg2 b13) (neg2 b14)
  have b36 : v 36 := u3x0 (d10756 v h) (neg2 b95) (neg2 b173)
  have b34 : v 34 := u16x0 (d14243 v h) b158 b4 (neg2 b36) (neg2 b102) b149 (neg2 b85) b333 b285 b18 (neg2 b20) b330 b282 (neg2 b75) (neg2 b73) b148
  have b22 : ¬ v 22 := u4x1 h.g4.c356 (neg2 b20) (neg2 b36) (neg2 b38)
  have b11 : ¬ v 11 := u4x1 h.g1.c95 (neg2 b2) (neg2 b34) (neg2 b38)
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b358 : ¬ v 358 := u3x0 h.g21.c1925 (neg2 b98) b11
  have b310 : ¬ v 310 := u3x0 h.g17.c1553 (neg2 b98) b11
  have b78 : v 78 := u6x0 (d9812 v h) (neg2 b73) b149 b147 b148 b18
  exact u10x10 (d14170 v h) (neg2 b78) b310 b358 b22 b12 (neg2 b85) b543 b544 (neg2 b62) (neg2 b93)

theorem d14250 (v : Nat → Prop) (h : Inputs v) : v 81 ∨ ¬ v 444 ∨ ¬ v 102 ∨ v 543 ∨ v 24 ∨ ¬ v 35 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : ¬ v 81 := fun z => rejected (Or.inl z)
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b476 : v 476 := u5x0 (d14093 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b18 : ¬ v 18 := u5x0 (d14238 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b66 : ¬ v 66 := u3x1 h.g26.c2307 (neg2 b444) b24
  have b608 : ¬ v 608 := u2x0 h.g38.c3394 b66
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b149 : ¬ v 149 := u2x0 h.g9.c807 b24
  have b20 : v 20 := u5x0 (d14152 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b5 : ¬ v 5 := u4x0 (d13879 v h) (neg2 b6) (neg2 b17) (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b21 : v 21 := u6x3 (d9888 v h) b81 (neg2 b73) b259 b257 b258
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b208 : v 208 := u19x0 (d14245 v h) b10 b81 b608 b576 (neg2 b27) (neg2 b61) (neg2 b102) (neg2 b35) b8 (neg2 b3) b217 b575 b80 (neg2 b62) b33 b5 (neg2 b6) (neg2 b69)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b153 : ¬ v 153 := u2x0 h.g9.c817 (neg2 b94)
  have b279 : ¬ v 279 := u3x0 h.g15.c1323 (neg2 b94) b25
  have b327 : ¬ v 327 := u3x0 h.g19.c1695 (neg2 b94) b25
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b58 : v 58 := u19x0 (d14249 v h) b158 b10 b81 (neg2 b27) b79 (neg2 b102) b543 b149 (neg2 b35) b8 b18 (neg2 b20) b80 (neg2 b62) b33 b5 (neg2 b6) (neg2 b69)
  have b1 : v 1 := u8x0 (d14220 v h) (neg2 b58) b328 b280 b279 b327 (neg2 b62) (neg2 b84)
  have b29 : ¬ v 29 := u14x1 (d14248 v h) (neg2 b58) b158 b153 (neg2 b21) b81 (neg2 b61) (neg2 b102) b149 (neg2 b35) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b7 : ¬ v 7 := u4x1 h.g0.c31 (neg2 b1) (neg2 b17) (neg2 b20)
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b101 : ¬ v 101 := u4x0 (d10462 v h) b29 b243 b242
  exact u10x10 (d14247 v h) b101 b7 (neg2 b1) b8 (neg2 b3) b217 (neg2 b72) (neg2 b57) b80 b212

theorem d14251 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 81 ∨ v 612 ∨ v 373 ∨ ¬ v 27 ∨ ¬ v 102 ∨ ¬ v 378 ∨ ¬ v 35 ∨ v 8 ∨ ¬ v 137 ∨ ¬ v 20 ∨ ¬ v 62 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b379 : v 379 := u2x0 h.g29.c2532 (neg2 b81)
  have b508 : ¬ v 508 := u2x0 h.g29.c2552 (neg2 b81)
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b348 : ¬ v 348 := u2x0 h.g21.c1845 (neg2 b62)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b37 : ¬ v 37 := u4x3 h.g5.c435 (neg2 b27) (neg2 b29) (neg2 b35)
  have b10 : ¬ v 10 := u4x1 h.g2.c211 (neg2 b6) (neg2 b27) (neg2 b29)
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b349 : ¬ v 349 := u3x0 h.g21.c1862 (neg2 b81) b37
  have b34 : v 34 := u10x4 (d14012 v h) (neg2 b102) (neg2 b379) b508 b612 b37 b10 b411 b507 b60
  have b4 : ¬ v 4 := u4x0 h.g2.c232 (neg2 b6) (neg2 b34) (neg2 b35)
  have b299 : ¬ v 299 := u7x4 (d11693 v h) (neg2 b62) (neg2 b379) b10 b8 b4 (neg2 b85)
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b351 : v 351 := u7x5 (d10095 v h) b10 (neg2 b85) b352 (neg2 b347) b349 b348
  have b9 : v 9 := u9x3 (d13386 v h) (neg2 b347) (neg2 b379) b10 b373 b544 b4 (neg2 b137) (neg2 b69)
  have b614 : ¬ v 614 := u3x0 h.g39.c3457 (neg2 b347) b37
  have b21 : v 21 := u3x2 h.g21.c1874 (neg2 b351) (neg2 b93)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  exact u9x9 (d12207 v h) b614 b373 (neg2 b378) b7 b37 b33 b612 b508 (neg2 b102)

theorem d14252 (v : Nat → Prop) (h : Inputs v) : v 208 ∨ v 29 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : ¬ v 208 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  exact u4x4 (d10462 v h) (neg2 b101) b29 b243 b242

theorem d14253 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ v 101 ∨ ¬ v 3 ∨ v 217 ∨ ¬ v 20 ∨ ¬ v 72 ∨ ¬ v 57 ∨ v 80 ∨ ¬ v 17 ∨ v 212 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b7 : ¬ v 7 := u4x1 h.g0.c31 (neg2 b1) (neg2 b17) (neg2 b20)
  exact u10x10 (d14247 v h) b101 b7 (neg2 b1) b8 (neg2 b3) b217 (neg2 b72) (neg2 b57) b80 b212

theorem d14254 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ ¬ v 102 ∨ ¬ v 378 ∨ v 24 ∨ ¬ v 35 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b20 : v 20 := u5x0 (d14152 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b476 : v 476 := u5x0 (d14093 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b18 : ¬ v 18 := u5x0 (d14238 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b324 : ¬ v 324 := u2x0 h.g19.c1665 (neg2 b62)
  have b276 : ¬ v 276 := u2x0 h.g14.c1293 (neg2 b62)
  have b5 : ¬ v 5 := u4x0 (d13879 v h) (neg2 b6) (neg2 b17) (neg2 b69)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b66 : ¬ v 66 := u3x1 h.g26.c2307 (neg2 b444) b24
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b373 : ¬ v 373 := u3x0 h.g23.c2050 (neg2 b61) b5
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b81 : v 81 := u10x0 (d14250 v h) (neg2 b444) (neg2 b102) b543 b24 (neg2 b35) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b377 : v 377 := u2x0 h.g26.c2280 (neg2 b81)
  have b325 : ¬ v 325 := u3x0 h.g19.c1682 (neg2 b81) b33
  have b277 : ¬ v 277 := u3x0 h.g15.c1310 (neg2 b81) b33
  have b29 : ¬ v 29 := u15x0 (d14251 v h) (neg2 b81) b612 b373 (neg2 b27) (neg2 b102) (neg2 b378) (neg2 b35) b8 (neg2 b137) (neg2 b20) (neg2 b62) b33 (neg2 b6) (neg2 b69)
  have b208 : v 208 := u3x0 (d14252 v h) b29 (neg2 b69)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b279 : ¬ v 279 := u3x0 h.g15.c1323 (neg2 b94) b25
  have b327 : ¬ v 327 := u3x0 h.g19.c1695 (neg2 b94) b25
  have b275 : ¬ v 275 := u8x0 (d12104 v h) (neg2 b2) (neg2 b137) b279 (neg2 b69) b280 b276 b277
  have b323 : ¬ v 323 := u7x0 (d12103 v h) (neg2 b137) b327 (neg2 b69) b328 b324 b325
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  exact u5x5 (d10304 v h) b5 (neg2 b377) b374 b375 b373

theorem d14255 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ v 37 ∨ v 10 ∨ ¬ v 21 ∨ v 612 ∨ ¬ v 65 ∨ v 99 ∨ v 444 ∨ ¬ v 102 ∨ v 571 ∨ v 411 ∨ ¬ v 35 ∨ v 572 ∨ v 339 ∨ v 291 ∨ v 18 ∨ ¬ v 476 ∨ v 507 ∨ v 5 ∨ ¬ v 6 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b99 : ¬ v 99 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b571 : ¬ v 571 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b572 : ¬ v 572 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b31 : v 31 := u3x2 h.g28.c2432 (neg2 b476) (neg2 b65)
  have b313 : ¬ v 313 := u2x0 h.g18.c1576 (neg2 b65)
  have b361 : ¬ v 361 := u2x0 h.g22.c1948 (neg2 b65)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b360 : ¬ v 360 := u2x0 h.g22.c1936 (neg2 b62)
  have b330 : ¬ v 330 := u2x0 h.g19.c1710 (neg2 b62)
  have b312 : ¬ v 312 := u2x0 h.g18.c1564 (neg2 b62)
  have b282 : ¬ v 282 := u2x0 h.g15.c1338 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b27 : v 27 := u10x0 (d14193 v h) (neg2 b58) (neg2 b101) b444 b443 b339 b291 (neg2 b62) b5 (neg2 b84)
  have b508 : ¬ v 508 := u5x2 (d14191 v h) (neg2 b65) (neg2 b27) (neg2 b35) (neg2 b476)
  have b14 : ¬ v 14 := u4x1 h.g2.c213 (neg2 b6) (neg2 b27) (neg2 b31)
  have b39 : ¬ v 39 := u4x3 h.g5.c437 (neg2 b27) (neg2 b31) (neg2 b35)
  have b34 : v 34 := u10x4 (d14012 v h) (neg2 b102) (neg2 b379) b508 b612 b37 b10 b411 b507 b60
  have b364 : ¬ v 364 := u3x0 h.g22.c1975 (neg2 b102) b39
  have b316 : ¬ v 316 := u3x0 h.g18.c1603 (neg2 b102) b39
  have b26 : ¬ v 26 := u4x0 h.g5.c428 (neg2 b27) (neg2 b34) (neg2 b35)
  have b4 : ¬ v 4 := u4x0 h.g2.c232 (neg2 b6) (neg2 b34) (neg2 b35)
  have b359 : ¬ v 359 := u6x3 (d10107 v h) b14 (neg2 b85) b364 b361 b360
  have b311 : ¬ v 311 := u6x5 (d10051 v h) b14 (neg2 b85) b316 b312 b313
  have b78 : ¬ v 78 := u9x1 (d14246 v h) (neg2 b101) b26 b4 (neg2 b85) b333 b285 b330 b282
  have b574 : ¬ v 574 := u2x0 h.g34.c3032 b359
  have b153 : v 153 := u10x7 (d13384 v h) b99 b78 b18 b26 (neg2 b21) b148 (neg2 b29) (neg2 b74) (neg2 b73)
  have b92 : ¬ v 92 := u5x4 (d10191 v h) b311 b574 b572 b571
  exact u2x2 h.g9.c816 (neg2 b153) b92

theorem d14256 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ v 612 ∨ v 444 ∨ ¬ v 102 ∨ ¬ v 378 ∨ v 149 ∨ ¬ v 35 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b476 : v 476 := u5x0 (d14093 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b20 : v 20 := u5x0 (d14152 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b18 : ¬ v 18 := u5x0 (d14238 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b576 : v 576 := u10x7 (d13085 v h) b19 b443 b575 b411 b8 (neg2 b62) (neg2 b93) b444 b18
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b31 : v 31 := u3x2 h.g28.c2432 (neg2 b476) (neg2 b65)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b571 : ¬ v 571 := u3x0 h.g34.c3011 (neg2 b378) b8
  have b572 : ¬ v 572 := u3x0 h.g34.c3020 (neg2 b62) b8
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b330 : ¬ v 330 := u2x0 h.g19.c1710 (neg2 b62)
  have b282 : ¬ v 282 := u2x0 h.g15.c1338 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b5 : ¬ v 5 := u4x0 (d13879 v h) (neg2 b6) (neg2 b17) (neg2 b69)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b58 : ¬ v 58 := u21x0 (d14255 v h) b37 b10 (neg2 b21) b612 (neg2 b65) b99 b444 (neg2 b102) b571 b411 (neg2 b35) b572 b339 b291 b18 (neg2 b476) b507 b5 (neg2 b6) (neg2 b69)
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b117 : v 117 := u6x3 (d9793 v h) b58 (neg2 b74) b119 b25 b118
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b30 : v 30 := u2x1 h.g7.c677 (neg2 b117)
  have b22 : ¬ v 22 := u4x1 h.g4.c356 (neg2 b20) (neg2 b36) (neg2 b38)
  have b39 : ¬ v 39 := u4x3 h.g5.c446 (neg2 b30) (neg2 b31) (neg2 b38)
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b508 : ¬ v 508 := u3x0 h.g29.c2558 (neg2 b65) b39
  have b78 : v 78 := u6x0 (d9812 v h) (neg2 b73) b149 b147 b148 b18
  have b379 : v 379 := u2x0 h.g29.c2529 (neg2 b78)
  have b34 : v 34 := u10x4 (d14012 v h) (neg2 b102) (neg2 b379) b508 b612 b37 b10 b411 b507 b60
  have b4 : ¬ v 4 := u4x0 h.g2.c232 (neg2 b6) (neg2 b34) (neg2 b35)
  have b26 : ¬ v 26 := u4x0 h.g5.c431 (neg2 b30) (neg2 b34) (neg2 b38)
  exact u9x9 (d14246 v h) (neg2 b101) (neg2 b78) b26 b4 (neg2 b85) b333 b285 b330 b282

theorem d14257 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ ¬ v 378 ∨ v 24 ∨ ¬ v 35 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b20 : v 20 := u5x0 (d14152 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b476 : v 476 := u5x0 (d14093 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b18 : ¬ v 18 := u5x0 (d14238 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b149 : ¬ v 149 := u2x0 h.g9.c807 b24
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b330 : ¬ v 330 := u2x0 h.g19.c1710 (neg2 b62)
  have b282 : ¬ v 282 := u2x0 h.g15.c1338 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b5 : ¬ v 5 := u4x0 (d13879 v h) (neg2 b6) (neg2 b17) (neg2 b69)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b444 : ¬ v 444 := u9x0 (d14254 v h) (neg2 b102) (neg2 b378) b24 (neg2 b35) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b576 : v 576 := u10x7 (d13085 v h) b19 b443 b575 b411 b8 (neg2 b62) (neg2 b93) b444 b18
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b79 : ¬ v 79 := u2x1 h.g35.c3057 (neg2 b576)
  have b66 : ¬ v 66 := u3x1 h.g35.c3064 (neg2 b576) b24
  have b31 : v 31 := u3x2 h.g28.c2432 (neg2 b476) (neg2 b65)
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b21 : ¬ v 21 := u11x0 (d14256 v h) b612 b444 (neg2 b102) (neg2 b378) b149 (neg2 b35) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b81 : v 81 := u6x0 (d9888 v h) (neg2 b73) b259 b21 b257 b258
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b380 : v 380 := u2x0 h.g30.c2658 (neg2 b81)
  have b508 : ¬ v 508 := u2x0 h.g29.c2552 (neg2 b81)
  have b122 : v 122 := u6x5 (d9797 v h) (neg2 b81) (neg2 b75) b124 b33 b123
  have b178 : v 178 := u6x5 (d9832 v h) b79 (neg2 b57) b179 b177 b5
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b12 : ¬ v 12 := u4x1 h.g2.c240 (neg2 b6) (neg2 b35) (neg2 b38)
  have b22 : ¬ v 22 := u4x1 h.g4.c356 (neg2 b20) (neg2 b36) (neg2 b38)
  have b26 : ¬ v 26 := u4x2 h.g0.c68 (neg2 b2) (neg2 b13) (neg2 b31)
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b334 : ¬ v 334 := u3x0 h.g19.c1747 (neg2 b101) b26
  have b78 : v 78 := u6x0 (d9812 v h) (neg2 b73) b149 b147 b148 b18
  have b4 : v 4 := u9x3 (d14246 v h) (neg2 b101) (neg2 b78) b26 (neg2 b85) b333 b285 b330 b282
  have b90 : ¬ v 90 := u4x0 (d9413 v h) (neg2 b4) (neg2 b69) (neg2 b137)
  have b34 : ¬ v 34 := u9x0 (d13971 v h) (neg2 b4) (neg2 b13) (neg2 b75) b79 b194 b192 (neg2 b2) (neg2 b6)
  have b14 : ¬ v 14 := u4x3 h.g0.c12 (neg2 b2) (neg2 b13) (neg2 b4)
  have b331 : ¬ v 331 := u3x0 h.g19.c1727 (neg2 b81) b34
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b329 : ¬ v 329 := u6x3 (d10070 v h) b90 b334 b331 b333 b330
  have b219 : v 219 := u6x3 (d9860 v h) b80 (neg2 b72) b218 b8 b217
  have b434 : ¬ v 434 := u2x0 h.g25.c2249 b329
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b433 : v 433 := u5x4 (d9916 v h) b60 (neg2 b380) b12 b434
  have b40 : ¬ v 40 := u4x3 h.g2.c242 (neg2 b6) (neg2 b16) (neg2 b35)
  have b281 : v 281 := u2x1 h.g25.c2246 (neg2 b433)
  exact u7x7 (d8780 v h) (neg2 b281) b507 b40 b34 b612 b508 (neg2 b102)

theorem d14258 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 58 ∨ ¬ v 14 ∨ ¬ v 21 ∨ v 249 ∨ ¬ v 3 ∨ ¬ v 57 ∨ ¬ v 17 ∨ v 247 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b249 : ¬ v 249 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b9 : ¬ v 9 := u4x1 h.g0.c32 (neg2 b1) (neg2 b17) (neg2 b21)
  have b13 : ¬ v 13 := u4x1 h.g0.c6 (neg2 b1) (neg2 b3) (neg2 b14)
  have b248 : v 248 := u6x2 (d9881 v h) (neg2 b58) (neg2 b57) b249 b9 b247
  exact u2x2 h.g13.c1204 (neg2 b248) b13

theorem d14259 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ v 1 ∨ ¬ v 58 ∨ v 25 ∨ v 327 ∨ v 279 ∨ ¬ v 62 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b327 : ¬ v 327 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b279 : ¬ v 279 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b280 : ¬ v 280 := u3x0 h.g15.c1330 (neg2 b101) b25
  have b328 : ¬ v 328 := u3x0 h.g19.c1702 (neg2 b101) b25
  exact u8x8 (d14220 v h) b1 (neg2 b58) b328 b280 b279 b327 (neg2 b62) (neg2 b84)

theorem d14260 (v : Nat → Prop) (h : Inputs v) : v 328 ∨ v 1 ∨ ¬ v 58 ∨ v 59 ∨ ¬ v 61 ∨ ¬ v 29 ∨ ¬ v 27 ∨ ¬ v 36 ∨ v 327 ∨ ¬ v 21 ∨ ¬ v 378 ∨ ¬ v 35 ∨ ¬ v 137 ∨ ¬ v 20 ∨ v 324 ∨ v 5 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b328 : ¬ v 328 := fun z => rejected (Or.inl z)
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b327 : ¬ v 327 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b324 : ¬ v 324 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b9 : v 9 := u13x4 (d14182 v h) (neg2 b58) b328 b327 (neg2 b29) b59 b1 (neg2 b137) (neg2 b27) (neg2 b61) b324 b5 (neg2 b69)
  have b323 : ¬ v 323 := u7x0 (d12103 v h) (neg2 b137) b327 (neg2 b69) b328 b324 b325
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b389 : v 389 := u5x4 (d9717 v h) (neg2 b61) (neg2 b377) b390 b5
  have b393 : v 393 := u5x2 (d9718 v h) b59 (neg2 b378) b394 b7
  have b43 : v 43 := u2x1 h.g23.c2089 (neg2 b389)
  have b44 : v 44 := u2x1 h.g23.c2100 (neg2 b393)
  exact u4x4 h.g6.c518 (neg2 b35) (neg2 b36) (neg2 b43) (neg2 b44)

theorem d14261 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 14 ∨ v 59 ∨ v 620 ∨ v 616 ∨ v 576 ∨ ¬ v 61 ∨ ¬ v 29 ∨ ¬ v 27 ∨ ¬ v 36 ∨ v 327 ∨ v 279 ∨ ¬ v 21 ∨ v 249 ∨ ¬ v 378 ∨ v 24 ∨ ¬ v 35 ∨ ¬ v 137 ∨ v 18 ∨ ¬ v 20 ∨ v 324 ∨ v 276 ∨ ¬ v 57 ∨ v 5 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b620 : ¬ v 620 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b616 : ¬ v 616 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b327 : ¬ v 327 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b279 : ¬ v 279 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b249 : ¬ v 249 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b324 : ¬ v 324 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b276 : ¬ v 276 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))))
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b615 : ¬ v 615 := u2x0 h.g39.c3462 (neg2 b58)
  have b619 : ¬ v 619 := u2x0 h.g39.c3504 (neg2 b58)
  have b1 : ¬ v 1 := u9x0 (d14258 v h) (neg2 b58) (neg2 b14) (neg2 b21) b249 (neg2 b3) (neg2 b57) (neg2 b17) b247
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b328 : v 328 := u17x0 (d14260 v h) b1 (neg2 b58) b59 (neg2 b61) (neg2 b29) (neg2 b27) (neg2 b36) b327 (neg2 b21) (neg2 b378) (neg2 b35) (neg2 b137) (neg2 b20) b324 b5 (neg2 b69)
  have b104 : v 104 := u2x1 h.g19.c1698 (neg2 b328)
  have b317 : v 317 := u4x0 (d10287 v h) (neg2 b104) b620 b619
  have b578 : v 578 := u6x3 (d10205 v h) b24 (neg2 b317) b576 b575 (neg2 b93)
  have b329 : ¬ v 329 := u3x1 h.g35.c3075 (neg2 b578) b18
  have b365 : ¬ v 365 := u3x1 h.g35.c3080 (neg2 b578) b24
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b103 : ¬ v 103 := u4x1 (d10279 v h) b365 b615 b616
  have b375 : ¬ v 375 := u4x0 (d12480 v h) (neg2 b137) (neg2 b69) b414
  have b280 : ¬ v 280 := u2x0 h.g15.c1326 b103
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b275 : ¬ v 275 := u8x0 (d12104 v h) (neg2 b2) (neg2 b137) b279 (neg2 b69) b280 b276 b277
  exact u2x2 h.g23.c2056 (neg2 b374) b275

theorem d14262 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ v 58 ∨ v 608 ∨ v 25 ∨ ¬ v 29 ∨ ¬ v 27 ∨ ¬ v 21 ∨ v 369 ∨ v 321 ∨ v 149 ∨ ¬ v 35 ∨ ¬ v 85 ∨ v 18 ∨ v 366 ∨ v 318 ∨ ¬ v 75 ∨ ¬ v 74 ∨ ¬ v 73 ∨ v 33 ∨ v 91 ∨ ¬ v 6 ∨ v 148 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inl z))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b369 : ¬ v 369 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b321 : ¬ v 321 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b318 : ¬ v 318 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b148 : ¬ v 148 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b607 : ¬ v 607 := u2x0 (d8418 v h) b25
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b124 : v 124 := u10x4 (d14242 v h) b58 b119 b25 (neg2 b27) (neg2 b35) (neg2 b75) (neg2 b74) b33 b91
  have b117 : v 117 := u6x3 (d9793 v h) b58 (neg2 b74) b119 b25 b118
  have b40 : v 40 := u2x1 h.g8.c697 (neg2 b124)
  have b30 : v 30 := u2x1 h.g7.c677 (neg2 b117)
  have b16 : ¬ v 16 := u4x1 h.g2.c242 (neg2 b6) (neg2 b35) (neg2 b40)
  have b22 : ¬ v 22 := u4x1 h.g4.c331 (neg2 b21) (neg2 b29) (neg2 b30)
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b78 : v 78 := u6x0 (d9812 v h) (neg2 b73) b149 b147 b148 b18
  have b367 : ¬ v 367 := u3x0 h.g22.c1996 (neg2 b78) b16
  have b319 : ¬ v 319 := u3x0 h.g18.c1624 (neg2 b78) b16
  have b365 : ¬ v 365 := u6x2 (d10113 v h) b16 (neg2 b85) b367 b366 b369
  have b317 : ¬ v 317 := u6x2 (d10057 v h) b16 (neg2 b85) b318 b319 b321
  have b610 : ¬ v 610 := u2x0 h.g38.c3411 b365
  exact u5x5 (d10263 v h) b317 b610 b608 (neg2 b101) b607

theorem d14263 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ v 34 ∨ v 58 ∨ v 25 ∨ ¬ v 29 ∨ ¬ v 27 ∨ ¬ v 36 ∨ v 158 ∨ ¬ v 21 ∨ v 149 ∨ ¬ v 35 ∨ v 18 ∨ ¬ v 20 ∨ ¬ v 75 ∨ ¬ v 74 ∨ ¬ v 73 ∨ v 118 ∨ v 148 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b148 : ¬ v 148 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b159 : v 159 := u11x1 (d14007 v h) b78 b149 (neg2 b75) (neg2 b73) b34 (neg2 b36) b158 (neg2 b20) b18 b148
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  have b40 : v 40 := u2x1 h.g9.c835 (neg2 b159)
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b32 : ¬ v 32 := u4x1 h.g5.c438 (neg2 b27) (neg2 b35) (neg2 b40)
  have b30 : ¬ v 30 := u4x3 h.g4.c331 (neg2 b21) (neg2 b22) (neg2 b29)
  have b119 : ¬ v 119 := u2x0 h.g8.c683 b32
  have b117 : ¬ v 117 := u2x0 h.g7.c677 b30
  exact u6x6 (d9793 v h) b58 (neg2 b74) b119 b117 b25 b118

theorem d14264 (v : Nat → Prop) (h : Inputs v) : ¬ v 124 ∨ ¬ v 78 ∨ v 595 ∨ v 596 ∨ v 369 ∨ v 321 ∨ ¬ v 35 ∨ ¬ v 85 ∨ v 366 ∨ v 318 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b124 : v 124 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b595 : ¬ v 595 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b596 : ¬ v 596 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b369 : ¬ v 369 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b321 : ¬ v 321 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b318 : ¬ v 318 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b40 : v 40 := u2x1 h.g8.c697 (neg2 b124)
  have b98 : v 98 := u2x1 h.g8.c695 (neg2 b124)
  have b16 : ¬ v 16 := u4x1 h.g2.c242 (neg2 b6) (neg2 b35) (neg2 b40)
  have b367 : ¬ v 367 := u3x0 h.g22.c1996 (neg2 b78) b16
  have b319 : ¬ v 319 := u3x0 h.g18.c1624 (neg2 b78) b16
  have b365 : ¬ v 365 := u6x2 (d10113 v h) b16 (neg2 b85) b367 b366 b369
  have b317 : ¬ v 317 := u6x2 (d10057 v h) b16 (neg2 b85) b318 b319 b321
  have b598 : ¬ v 598 := u2x0 h.g37.c3288 b365
  exact u5x5 (d10239 v h) b317 (neg2 b98) b595 b596 b598

theorem d14265 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 595 ∨ v 58 ∨ v 596 ∨ v 576 ∨ v 25 ∨ ¬ v 27 ∨ ¬ v 36 ∨ v 543 ∨ v 24 ∨ ¬ v 35 ∨ v 544 ∨ ¬ v 85 ∨ v 575 ∨ ¬ v 20 ∨ v 366 ∨ v 318 ∨ ¬ v 75 ∨ ¬ v 74 ∨ v 33 ∨ v 91 ∨ ¬ v 6 ∨ ¬ v 93 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b595 : ¬ v 595 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b596 : ¬ v 596 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b318 : ¬ v 318 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))
  have b369 : ¬ v 369 := u3x0 h.g22.c2011 (neg2 b93) b24
  have b321 : ¬ v 321 := u3x0 h.g18.c1639 (neg2 b93) b24
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b124 : ¬ v 124 := u11x0 (d14264 v h) (neg2 b78) b595 b596 b369 b321 (neg2 b35) (neg2 b85) b366 b318 (neg2 b6)
  have b119 : v 119 := u10x1 (d14242 v h) b58 b25 (neg2 b27) b124 (neg2 b35) (neg2 b75) (neg2 b74) b33 b91
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b32 : v 32 := u2x1 h.g8.c683 (neg2 b119)
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b16 : ¬ v 16 := u4x1 h.g2.c214 (neg2 b6) (neg2 b27) (neg2 b32)
  have b317 : v 317 := u20x2 (d14183 v h) (neg2 b38) b58 b16 (neg2 b36) b595 b575 (neg2 b85) b25 b596 b576 (neg2 b27) b543 b544 (neg2 b35) b24 (neg2 b20) (neg2 b74) b118 (neg2 b93)
  have b319 : ¬ v 319 := u3x0 h.g18.c1624 (neg2 b78) b16
  exact u6x6 (d10057 v h) b16 (neg2 b85) (neg2 b317) b318 b319 b321

theorem d14266 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ ¬ v 378 ∨ v 24 ∨ ¬ v 35 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : ¬ v 58 := fun z => rejected (Or.inl z)
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b18 : ¬ v 18 := u5x0 (d14238 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b476 : v 476 := u5x0 (d14093 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b102 : ¬ v 102 := u8x0 (d14257 v h) (neg2 b378) b24 (neg2 b35) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b208 : v 208 := u4x1 (d10312 v h) (neg2 b243) b207 b206
  have b444 : v 444 := u5x3 (d7213 v h) (neg2 b476) b443 (neg2 b208) (neg2 b173)
  have b66 : ¬ v 66 := u3x1 h.g26.c2307 (neg2 b444) b24
  have b608 : ¬ v 608 := u2x0 h.g38.c3394 b66
  have b5 : ¬ v 5 := u4x0 (d13879 v h) (neg2 b6) (neg2 b17) (neg2 b69)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b596 : ¬ v 596 := u3x0 h.g37.c3275 (neg2 b61) b5
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b29 : v 29 := u3x2 h.g13.c1185 (neg2 b243) (neg2 b94)
  have b153 : ¬ v 153 := u2x0 h.g9.c817 (neg2 b94)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b36 : v 36 := u3x0 (d10756 v h) (neg2 b95) (neg2 b173)
  have b158 : ¬ v 158 := u2x0 h.g9.c831 (neg2 b95)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b21 : v 21 := u3x2 h.g13.c1184 (neg2 b243) (neg2 b93)
  have b20 : v 20 := u5x0 (d14152 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b369 : ¬ v 369 := u3x0 h.g22.c2011 (neg2 b93) b24
  have b321 : ¬ v 321 := u3x0 h.g18.c1639 (neg2 b93) b24
  have b149 : ¬ v 149 := u2x0 h.g9.c807 b24
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b366 : ¬ v 366 := u2x0 h.g22.c1982 (neg2 b62)
  have b318 : ¬ v 318 := u2x0 h.g18.c1610 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b101 : ¬ v 101 := u22x0 (d14262 v h) b58 b608 b25 (neg2 b29) (neg2 b27) (neg2 b21) b369 b321 b149 (neg2 b35) (neg2 b85) b18 b366 b318 (neg2 b75) (neg2 b74) (neg2 b73) b33 b91 (neg2 b6) b148
  have b1 : ¬ v 1 := u10x0 (d14253 v h) b101 (neg2 b3) b217 (neg2 b20) (neg2 b72) (neg2 b57) b80 (neg2 b17) b212
  have b595 : ¬ v 595 := u2x0 (d8413 v h) b1
  have b78 : ¬ v 78 := u23x0 (d14265 v h) b595 b58 b596 b576 b25 (neg2 b27) (neg2 b36) b543 b24 (neg2 b35) b544 (neg2 b85) b575 (neg2 b20) b366 b318 (neg2 b75) (neg2 b74) b33 b91 (neg2 b6) (neg2 b93)
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  have b34 : v 34 := u18x1 (d14263 v h) b78 b58 b25 (neg2 b29) (neg2 b27) (neg2 b36) b158 (neg2 b21) b149 (neg2 b35) b18 (neg2 b20) (neg2 b75) (neg2 b74) (neg2 b73) b118 b148
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b26 : ¬ v 26 := u4x0 h.g5.c428 (neg2 b27) (neg2 b34) (neg2 b35)
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b154 : v 154 := u10x4 (d6592 v h) b78 (neg2 b21) b26 b149 b153 (neg2 b29) (neg2 b61) b148 b18
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  have b32 : v 32 := u2x1 h.g9.c821 (neg2 b154)
  have b124 : v 124 := u6x2 (d9796 v h) b58 (neg2 b75) b33 b123 b122
  have b40 : ¬ v 40 := u4x3 h.g5.c438 (neg2 b27) (neg2 b32) (neg2 b35)
  exact u2x2 h.g8.c697 (neg2 b124) b40

theorem d14267 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ v 24 ∨ ¬ v 35 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b20 : v 20 := u5x0 (d14152 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b476 : v 476 := u5x0 (d14093 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b18 : ¬ v 18 := u5x0 (d14238 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b324 : ¬ v 324 := u2x0 h.g19.c1665 (neg2 b62)
  have b276 : ¬ v 276 := u2x0 h.g14.c1293 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b5 : ¬ v 5 := u4x0 (d13879 v h) (neg2 b6) (neg2 b17) (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b102 : ¬ v 102 := u8x0 (d14257 v h) (neg2 b378) b24 (neg2 b35) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b249 : ¬ v 249 := u2x0 h.g13.c1205 b102
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b208 : v 208 := u4x1 (d10312 v h) (neg2 b243) b207 b206
  have b21 : v 21 := u3x2 h.g13.c1184 (neg2 b243) (neg2 b93)
  have b279 : ¬ v 279 := u3x0 h.g15.c1324 (neg2 b95) b33
  have b327 : ¬ v 327 := u3x0 h.g19.c1696 (neg2 b95) b33
  have b36 : v 36 := u3x0 (d10756 v h) (neg2 b95) (neg2 b173)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b444 : v 444 := u5x3 (d7213 v h) (neg2 b476) b443 (neg2 b208) (neg2 b173)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b29 : v 29 := u3x2 h.g13.c1185 (neg2 b243) (neg2 b94)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b66 : ¬ v 66 := u3x1 h.g26.c2307 (neg2 b444) b24
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b608 : ¬ v 608 := u2x0 h.g38.c3394 b66
  have b616 : ¬ v 616 := u2x0 h.g39.c3476 b66
  have b620 : ¬ v 620 := u2x0 h.g39.c3518 b66
  have b607 : ¬ v 607 := u2x0 (d8418 v h) b25
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b58 : v 58 := u8x0 (d14266 v h) (neg2 b378) b24 (neg2 b35) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b14 : ¬ v 14 := u26x1 (d14261 v h) (neg2 b58) b59 b620 b616 b576 (neg2 b61) (neg2 b29) (neg2 b27) (neg2 b36) b327 b279 (neg2 b21) b249 (neg2 b378) b24 (neg2 b35) (neg2 b137) b18 (neg2 b20) b324 b276 (neg2 b57) b5 (neg2 b17) (neg2 b69)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b219 : v 219 := u6x3 (d9860 v h) b80 (neg2 b72) b218 b8 b217
  have b101 : v 101 := u2x1 h.g12.c1081 (neg2 b219)
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b1 : v 1 := u8x1 (d14259 v h) (neg2 b101) (neg2 b58) b25 b327 b279 (neg2 b62) (neg2 b84)
  exact u12x12 (d14244 v h) (neg2 b16) (neg2 b95) (neg2 b1) (neg2 b58) (neg2 b101) b607 b608 (neg2 b35) (neg2 b3) (neg2 b62) (neg2 b6) (neg2 b84)

theorem d14268 (v : Nat → Prop) (h : Inputs v) : v 124 ∨ v 10 ∨ ¬ v 22 ∨ v 81 ∨ v 58 ∨ ¬ v 35 ∨ ¬ v 3 ∨ ¬ v 20 ∨ ¬ v 62 ∨ v 252 ∨ v 33 ∨ v 91 ∨ v 172 ∨ ¬ v 6 ∨ ¬ v 173 := by
  apply Classical.byContradiction
  intro rejected
  have b124 : ¬ v 124 := fun z => rejected (Or.inl z)
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b172 : ¬ v 172 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b36 : ¬ v 36 := u4x2 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b38)
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b27 : v 27 := u4x2 (d8494 v h) (neg2 b62) b36 b172
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b119 : v 119 := u10x1 (d14242 v h) b58 b25 (neg2 b27) b124 (neg2 b35) (neg2 b75) (neg2 b74) b33 b91
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b32 : v 32 := u2x1 h.g8.c683 (neg2 b119)
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  exact u4x4 h.g2.c214 (neg2 b6) (neg2 b16) (neg2 b27) (neg2 b32)

theorem d14269 (v : Nat → Prop) (h : Inputs v) : v 24 ∨ ¬ v 35 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : ¬ v 24 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b476 : v 476 := u5x0 (d14093 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b18 : ¬ v 18 := u5x0 (d14238 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b20 : v 20 := u5x0 (d14152 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b366 : ¬ v 366 := u2x0 h.g22.c1982 (neg2 b62)
  have b318 : ¬ v 318 := u2x0 h.g18.c1610 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b5 : ¬ v 5 := u4x0 (d13879 v h) (neg2 b6) (neg2 b17) (neg2 b69)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b172 : ¬ v 172 := u3x0 h.g10.c899 (neg2 b84) b5
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b149 : ¬ v 149 := u2x0 h.g9.c807 b24
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b321 : ¬ v 321 := u3x0 h.g18.c1639 (neg2 b93) b24
  have b369 : ¬ v 369 := u3x0 h.g22.c2011 (neg2 b93) b24
  have b378 : ¬ v 378 := u7x0 (d14267 v h) b24 (neg2 b35) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b78 : ¬ v 78 := u2x1 h.g27.c2403 b378
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b79 : ¬ v 79 := u2x1 h.g27.c2404 b378
  have b81 : ¬ v 81 := u2x1 h.g27.c2406 b378
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b319 : ¬ v 319 := u2x0 h.g18.c1621 b82
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  have b21 : v 21 := u6x3 (d9888 v h) b81 (neg2 b73) b259 b257 b258
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b124 : v 124 := u15x0 (d14268 v h) b10 (neg2 b22) b81 b58 (neg2 b35) (neg2 b3) (neg2 b20) (neg2 b62) b252 b33 b91 b172 (neg2 b6) (neg2 b173)
  have b102 : ¬ v 102 := u2x1 h.g8.c696 (neg2 b124)
  have b40 : v 40 := u2x1 h.g8.c697 (neg2 b124)
  have b98 : v 98 := u2x1 h.g8.c695 (neg2 b124)
  have b254 : ¬ v 254 := u2x0 h.g14.c1219 b102
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b16 : ¬ v 16 := u4x1 h.g2.c242 (neg2 b6) (neg2 b35) (neg2 b40)
  have b179 : ¬ v 179 := u2x0 h.g10.c930 (neg2 b98)
  have b253 : v 253 := u6x5 (d9884 v h) b81 (neg2 b72) b254 b10 b252
  have b208 : v 208 := u4x1 (d10312 v h) (neg2 b243) b207 b206
  have b317 : ¬ v 317 := u6x2 (d10057 v h) b16 (neg2 b85) b318 b319 b321
  have b365 : ¬ v 365 := u6x2 (d10113 v h) b16 (neg2 b85) b367 b366 b369
  have b178 : v 178 := u6x5 (d9832 v h) b79 (neg2 b57) b179 b177 b5
  have b14 : v 14 := u2x1 h.g14.c1218 (neg2 b253)
  have b444 : v 444 := u5x3 (d7213 v h) (neg2 b476) b443 (neg2 b208) (neg2 b173)
  have b598 : ¬ v 598 := u2x0 h.g37.c3288 b365
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b1 : ¬ v 1 := u4x0 h.g0.c6 (neg2 b13) (neg2 b3) (neg2 b14)
  have b596 : ¬ v 596 := u3x0 h.g37.c3275 (neg2 b61) b5
  have b595 : ¬ v 595 := u2x0 (d8413 v h) b1
  exact u5x5 (d10239 v h) b317 (neg2 b98) b595 b596 b598

theorem d14270 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ v 316 ∨ v 364 ∨ v 328 ∨ v 280 ∨ v 576 ∨ v 327 ∨ v 279 ∨ ¬ v 14 ∨ v 8 ∨ v 19 ∨ v 18 ∨ ¬ v 62 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b316 : ¬ v 316 := fun z => rejected (Or.inr (Or.inl z))
  have b364 : ¬ v 364 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b327 : ¬ v 327 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b279 : ¬ v 279 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b1 : v 1 := u8x0 (d14220 v h) (neg2 b58) b328 b280 b279 b327 (neg2 b62) (neg2 b84)
  have b444 : v 444 := u10x8 (d13085 v h) b19 b443 b575 b411 b8 (neg2 b62) (neg2 b93) b576 b18
  have b13 : ¬ v 13 := u4x1 h.g0.c6 (neg2 b1) (neg2 b3) (neg2 b14)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b313 : ¬ v 313 := u3x0 h.g18.c1577 (neg2 b58) b13
  have b361 : ¬ v 361 := u3x0 h.g22.c1949 (neg2 b58) b13
  exact u10x10 (d6587 v h) (neg2 b84) b316 b364 b313 b361 b13 b575 b576 (neg2 b61) (neg2 b93)

theorem d14271 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ v 327 ∨ v 279 ∨ ¬ v 27 ∨ ¬ v 14 ∨ ¬ v 35 ∨ v 8 ∨ v 19 ∨ v 18 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 5 ∨ ¬ v 6 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b327 : ¬ v 327 := fun z => rejected (Or.inr (Or.inl z))
  have b279 : ¬ v 279 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b31 : ¬ v 31 := u4x3 h.g2.c213 (neg2 b6) (neg2 b14) (neg2 b27)
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b576 : ¬ v 576 := u2x0 h.g35.c3056 b65
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b39 : ¬ v 39 := u4x3 h.g2.c241 (neg2 b6) (neg2 b14) (neg2 b35)
  have b228 : ¬ v 228 := u2x0 h.g12.c1108 b39
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b364 : ¬ v 364 := u3x0 h.g22.c1975 (neg2 b102) b39
  have b316 : ¬ v 316 := u3x0 h.g18.c1603 (neg2 b102) b39
  have b36 : v 36 := u6x2 (d9868 v h) b80 (neg2 b75) b229 b227 b228
  have b58 : ¬ v 58 := u14x0 (d14270 v h) b316 b364 b328 b280 b576 b327 b279 (neg2 b14) b8 b19 b18 (neg2 b62) (neg2 b69)
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b119 : v 119 := u10x1 (d14242 v h) b58 b25 (neg2 b27) b124 (neg2 b35) (neg2 b75) (neg2 b74) b33 b91
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b98 : v 98 := u2x1 h.g8.c681 (neg2 b119)
  have b101 : ¬ v 101 := u2x1 h.g8.c682 (neg2 b119)
  have b12 : ¬ v 12 := u4x1 h.g2.c240 (neg2 b6) (neg2 b35) (neg2 b38)
  have b22 : ¬ v 22 := u4x1 h.g4.c356 (neg2 b20) (neg2 b36) (neg2 b38)
  have b30 : ¬ v 30 := u4x1 h.g5.c436 (neg2 b27) (neg2 b35) (neg2 b38)
  have b179 : ¬ v 179 := u2x0 h.g10.c930 (neg2 b98)
  have b208 : v 208 := u4x1 (d10309 v h) b101 b207 b206
  have b64 : ¬ v 64 := u3x1 h.g28.c2431 (neg2 b476) b30
  have b444 : v 444 := u5x3 (d7213 v h) (neg2 b476) b443 (neg2 b208) (neg2 b173)
  have b380 : v 380 := u2x0 h.g30.c2653 b64
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b178 : v 178 := u6x5 (d9832 v h) b79 (neg2 b57) b179 b177 b5
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b4 : ¬ v 4 := u4x2 h.g0.c12 (neg2 b2) (neg2 b13) (neg2 b14)
  have b543 : ¬ v 543 := u3x0 h.g31.c2712 (neg2 b376) b4
  have b329 : ¬ v 329 := u10x0 (d12160 v h) b576 b543 b4 (neg2 b85) b18 b575 b544 b22 (neg2 b93)
  have b434 : ¬ v 434 := u2x0 h.g25.c2249 b329
  have b433 : v 433 := u5x4 (d9916 v h) b60 (neg2 b380) b12 b434
  have b305 : ¬ v 305 := u2x1 h.g25.c2247 (neg2 b433)
  have b281 : v 281 := u2x1 h.g25.c2246 (neg2 b433)
  have b546 : v 546 := u5x1 (d10135 v h) b305 b544 b543 (neg2 b85)
  have b578 : v 578 := u6x3 (d10200 v h) (neg2 b281) b18 b576 b575 (neg2 b93)
  have b353 : v 353 := u2x1 h.g31.c2735 (neg2 b546)
  exact u3x3 h.g35.c3079 (neg2 b578) (neg2 b353) b22

theorem d14272 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b476 : v 476 := u5x0 (d14093 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b20 : v 20 := u5x0 (d14152 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b18 : ¬ v 18 := u5x0 (d14238 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b324 : ¬ v 324 := u2x0 h.g19.c1665 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b583 : ¬ v 583 := u2x0 (d8439 v h) b33
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b5 : ¬ v 5 := u4x0 (d13879 v h) (neg2 b6) (neg2 b17) (neg2 b69)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b24 : v 24 := u6x0 (d14269 v h) (neg2 b35) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b218 : v 218 := u6x2 (d9860 v h) b80 (neg2 b72) b219 b8 b217
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b94 : v 94 := u2x1 h.g12.c1078 (neg2 b218)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b31 : ¬ v 31 := u4x3 h.g2.c213 (neg2 b6) (neg2 b14) (neg2 b27)
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b279 : ¬ v 279 := u3x0 h.g15.c1323 (neg2 b94) b25
  have b327 : ¬ v 327 := u3x0 h.g19.c1695 (neg2 b94) b25
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b584 : ¬ v 584 := u2x0 h.g36.c3138 b65
  have b102 : ¬ v 102 := u15x0 (d14271 v h) b327 b279 (neg2 b27) (neg2 b14) (neg2 b35) b8 b19 b18 (neg2 b20) (neg2 b476) b33 b5 (neg2 b6) (neg2 b69)
  have b249 : ¬ v 249 := u2x0 h.g13.c1205 b102
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b208 : v 208 := u4x1 (d10312 v h) (neg2 b243) b207 b206
  have b21 : v 21 := u3x2 h.g13.c1184 (neg2 b243) (neg2 b93)
  have b29 : v 29 := u3x2 h.g13.c1185 (neg2 b243) (neg2 b94)
  have b36 : v 36 := u3x0 (d10756 v h) (neg2 b95) (neg2 b173)
  have b444 : v 444 := u5x3 (d7213 v h) (neg2 b476) b443 (neg2 b208) (neg2 b173)
  have b32 : ¬ v 32 := u4x3 h.g4.c333 (neg2 b21) (neg2 b24) (neg2 b29)
  have b40 : ¬ v 40 := u4x3 h.g4.c358 (neg2 b20) (neg2 b24) (neg2 b36)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b119 : ¬ v 119 := u2x0 h.g8.c683 b32
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b124 : ¬ v 124 := u2x0 h.g8.c697 b40
  have b58 : v 58 := u10x0 (d14242 v h) b119 b25 (neg2 b27) b124 (neg2 b35) (neg2 b75) (neg2 b74) b33 b91
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b620 : ¬ v 620 := u2x0 h.g39.c3518 b66
  have b619 : ¬ v 619 := u2x0 h.g39.c3504 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b1 : ¬ v 1 := u9x0 (d14258 v h) (neg2 b58) (neg2 b14) (neg2 b21) b249 (neg2 b3) (neg2 b57) (neg2 b17) b247
  have b328 : v 328 := u17x0 (d14260 v h) b1 (neg2 b58) b59 (neg2 b61) (neg2 b29) (neg2 b27) (neg2 b36) b327 (neg2 b21) (neg2 b378) (neg2 b35) (neg2 b137) (neg2 b20) b324 b5 (neg2 b69)
  have b104 : v 104 := u2x1 h.g19.c1698 (neg2 b328)
  have b317 : v 317 := u4x0 (d10287 v h) (neg2 b104) b620 b619
  have b441 : ¬ v 441 := u2x0 h.g25.c2269 (neg2 b317)
  have b413 : ¬ v 413 := u3x0 h.g24.c2189 (neg2 b317) b16
  have b546 : v 546 := u6x2 (d10138 v h) (neg2 b317) b16 b544 b543 (neg2 b85)
  have b586 : v 586 := u6x2 (d10222 v h) b40 (neg2 b317) (neg2 b95) b584 b583
  have b442 : v 442 := u5x2 (d9924 v h) b60 (neg2 b382) b16 b441
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b353 : v 353 := u2x1 h.g31.c2735 (neg2 b546)
  have b329 : v 329 := u2x1 h.g26.c2271 (neg2 b442)
  have b12 : v 12 := u3x2 h.g25.c2195 (neg2 b414) (neg2 b353)
  have b38 : v 38 := u3x2 h.g36.c3161 (neg2 b586) (neg2 b353)
  have b34 : v 34 := u3x2 h.g36.c3157 (neg2 b586) (neg2 b329)
  have b4 : v 4 := u3x2 h.g31.c2737 (neg2 b546) (neg2 b329)
  exact u4x4 h.g2.c235 (neg2 b4) (neg2 b12) (neg2 b34) (neg2 b38)

theorem d14273 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ v 7 ∨ ¬ v 21 ∨ v 59 ∨ ¬ v 39 ∨ v 508 ∨ v 612 ∨ ¬ v 444 ∨ ¬ v 378 ∨ v 373 ∨ ¬ v 102 ∨ ¬ v 20 ∨ ¬ v 75 ∨ v 33 ∨ v 123 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b614 : v 614 := u9x0 (d12207 v h) b373 (neg2 b378) b7 b37 b33 b612 b508 (neg2 b102)
  have b509 : ¬ v 509 := u12x4 (d12435 v h) b33 (neg2 b39) b59 (neg2 b444) (neg2 b614) b123 b373 (neg2 b36) (neg2 b20) b124 (neg2 b75)
  have b347 : ¬ v 347 := u3x1 h.g39.c3457 (neg2 b614) b37
  exact u4x4 (d10119 v h) b347 b509 b508 b507

theorem d14274 (v : Nat → Prop) (h : Inputs v) : v 1 ∨ ¬ v 21 ∨ v 59 ∨ v 25 ∨ ¬ v 39 ∨ v 508 ∨ v 612 ∨ ¬ v 444 ∨ ¬ v 58 ∨ ¬ v 102 ∨ ¬ v 20 ∨ ¬ v 62 ∨ v 33 ∨ v 123 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : ¬ v 1 := fun z => rejected (Or.inl z)
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b9 : v 9 := u6x1 (d14030 v h) (neg2 b58) b1 b508 b33 (neg2 b84)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b36 : ¬ v 36 := u15x0 (d14273 v h) b7 (neg2 b21) b59 (neg2 b39) b508 b612 (neg2 b444) (neg2 b378) b373 (neg2 b102) (neg2 b20) (neg2 b75) b33 b123
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b279 : ¬ v 279 := u3x0 h.g15.c1323 (neg2 b94) b25
  have b327 : ¬ v 327 := u3x0 h.g19.c1695 (neg2 b94) b25
  exact u8x8 (d14220 v h) b1 (neg2 b58) b328 b280 b279 b327 (neg2 b62) (neg2 b84)

theorem d14275 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ v 59 ∨ v 25 ∨ ¬ v 39 ∨ v 508 ∨ v 612 ∨ ¬ v 444 ∨ ¬ v 58 ∨ ¬ v 102 ∨ ¬ v 2 ∨ ¬ v 137 ∨ ¬ v 20 ∨ ¬ v 62 ∨ v 33 ∨ v 123 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b1 : v 1 := u15x0 (d14274 v h) (neg2 b21) b59 b25 (neg2 b39) b508 b612 (neg2 b444) (neg2 b58) (neg2 b102) (neg2 b20) (neg2 b62) b33 b123 (neg2 b69)
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b9 : ¬ v 9 := u4x1 h.g0.c32 (neg2 b1) (neg2 b17) (neg2 b21)
  have b299 : ¬ v 299 := u7x4 (d11693 v h) (neg2 b62) (neg2 b379) b10 b8 b4 (neg2 b85)
  have b347 : ¬ v 347 := u9x0 (d13386 v h) (neg2 b379) b10 b9 b373 b544 b4 (neg2 b137) (neg2 b69)
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  exact u4x4 (d10119 v h) b347 b509 b508 b507

theorem d14276 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 13 ∨ ¬ v 39 ∨ v 508 ∨ v 612 ∨ ¬ v 379 ∨ v 411 ∨ ¬ v 378 ∨ ¬ v 102 ∨ v 8 ∨ ¬ v 85 ∨ ¬ v 2 ∨ ¬ v 62 ∨ v 507 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b34 : ¬ v 34 := u4x2 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b39)
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b37 : ¬ v 37 := u4x2 h.g1.c108 (neg2 b9) (neg2 b13) (neg2 b39)
  have b10 : v 10 := u10x6 (d14012 v h) (neg2 b102) (neg2 b379) b508 b612 b34 b37 b411 b507 b60
  have b347 : v 347 := u9x2 (d13822 v h) b508 b612 b37 b34 (neg2 b102) b411 b507 b60
  have b4 : ¬ v 4 := u4x2 h.g0.c10 (neg2 b2) (neg2 b9) (neg2 b10)
  have b614 : ¬ v 614 := u3x0 h.g39.c3457 (neg2 b347) b37
  have b509 : v 509 := u12x2 (d12964 v h) (neg2 b378) b507 b612 b508 b34 b8 (neg2 b62) b544 b4 (neg2 b85) (neg2 b102)
  have b299 : ¬ v 299 := u5x1 (d10275 v h) b37 b614 b612 (neg2 b102)
  exact u2x2 h.g29.c2560 (neg2 b509) b299

theorem d14277 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b35 : ¬ v 35 := u5x0 (d14272 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b476 : v 476 := u5x0 (d14093 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b18 : ¬ v 18 := u5x0 (d14238 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b20 : v 20 := u5x0 (d14152 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b5 : ¬ v 5 := u4x0 (d13879 v h) (neg2 b6) (neg2 b17) (neg2 b69)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b172 : ¬ v 172 := u3x0 h.g10.c899 (neg2 b84) b5
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b540 : ¬ v 540 := u2x0 h.g31.c2678 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b444 : v 444 := u10x1 (d14155 v h) (neg2 b58) b443 b339 b291 (neg2 b102) b35 (neg2 b62) b5 (neg2 b84)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b193 : v 193 := u5x1 (d8224 v h) b35 b172 b192 (neg2 b444)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b508 : ¬ v 508 := u3x0 h.g29.c2555 (neg2 b61) b35
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b21 : ¬ v 21 := u17x0 (d14275 v h) b59 b25 (neg2 b39) b508 b612 (neg2 b444) (neg2 b58) (neg2 b102) (neg2 b2) (neg2 b137) (neg2 b20) (neg2 b62) b33 b123 (neg2 b17) (neg2 b69)
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b178 : v 178 := u6x5 (d9833 v h) (neg2 b58) (neg2 b57) b179 b177 b5
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b9 : ¬ v 9 := u15x0 (d14276 v h) (neg2 b13) (neg2 b39) b508 b612 (neg2 b379) b411 (neg2 b378) (neg2 b102) b8 (neg2 b85) (neg2 b2) (neg2 b62) b507 b60
  have b249 : v 249 := u6x3 (d9881 v h) (neg2 b58) (neg2 b57) b248 b9 b247
  have b1 : v 1 := u7x5 (d13534 v h) b63 b33 b9 b540 b373 (neg2 b84)
  have b15 : v 15 := u2x1 h.g13.c1207 (neg2 b249)
  have b14 : ¬ v 14 := u4x3 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3)
  have b16 : ¬ v 16 := u4x3 h.g0.c7 (neg2 b1) (neg2 b15) (neg2 b3)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  exact u6x6 (d9860 v h) b80 (neg2 b72) b218 b219 b8 b217

theorem d14278 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ v 411 ∨ ¬ v 378 ∨ v 149 ∨ v 10 ∨ ¬ v 21 ∨ ¬ v 39 ∨ v 508 ∨ v 612 ∨ ¬ v 444 ∨ v 59 ∨ ¬ v 38 ∨ ¬ v 102 ∨ v 18 ∨ ¬ v 20 ∨ ¬ v 75 ∨ ¬ v 73 ∨ v 33 ∨ v 123 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b22 : ¬ v 22 := u4x1 h.g4.c356 (neg2 b20) (neg2 b36) (neg2 b38)
  have b7 : v 7 := u15x1 (d14273 v h) (neg2 b36) (neg2 b21) b59 (neg2 b39) b508 b612 (neg2 b444) (neg2 b378) b373 (neg2 b102) (neg2 b20) (neg2 b75) b33 b123
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b78 : v 78 := u6x0 (d9812 v h) (neg2 b73) b149 b147 b148 b18
  have b379 : ¬ v 379 := u10x1 (d14012 v h) (neg2 b102) b508 b612 b34 b37 b10 b411 b507 b60
  exact u2x2 h.g29.c2529 b379 (neg2 b78)

theorem d14279 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 29 ∨ v 1 ∨ v 327 ∨ v 279 ∨ v 10 ∨ ¬ v 21 ∨ v 508 ∨ ¬ v 61 ∨ v 373 ∨ ¬ v 27 ∨ v 328 ∨ v 280 ∨ v 95 ∨ ¬ v 20 ∨ ¬ v 62 ∨ v 272 ∨ v 267 ∨ v 252 ∨ v 33 ∨ v 5 ∨ ¬ v 6 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b327 : ¬ v 327 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b279 : ¬ v 279 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b272 : ¬ v 272 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b267 : ¬ v 267 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))
  have b540 : ¬ v 540 := u3x0 h.g31.c2681 (neg2 b61) b5
  have b77 : v 77 := u2x0 h.g18.c1655 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b76 : v 76 := u2x0 h.g14.c1283 (neg2 b62)
  have b70 : ¬ v 70 := u2x0 (d9093 v h) b5
  have b377 : v 377 := u2x0 h.g26.c2277 (neg2 b78)
  have b379 : v 379 := u2x0 h.g29.c2529 (neg2 b78)
  have b81 : v 81 := u15x4 (d14240 v h) b95 (neg2 b377) (neg2 b29) b10 (neg2 b27) (neg2 b61) (neg2 b77) (neg2 b72) (neg2 b76) b272 b267 b252 b5 (neg2 b6)
  have b9 : v 9 := u8x1 (d12961 v h) b33 (neg2 b379) b508 b540 b373 b1 (neg2 b84)
  have b7 : v 7 := u10x0 (d10540 v h) b280 (neg2 b81) (neg2 b62) b1 b70 b328 b279 b33 b327
  exact u4x4 h.g0.c47 (neg2 b7) (neg2 b9) (neg2 b20) (neg2 b21)

theorem d14280 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 1 ∨ v 327 ∨ v 279 ∨ v 153 ∨ v 543 ∨ v 411 ∨ v 10 ∨ ¬ v 21 ∨ ¬ v 444 ∨ v 373 ∨ ¬ v 27 ∨ v 35 ∨ v 8 ∨ v 18 ∨ ¬ v 20 ∨ ¬ v 62 ∨ v 33 ∨ v 5 ∨ ¬ v 6 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inl z))
  have b327 : ¬ v 327 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b279 : ¬ v 279 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b508 : ¬ v 508 := u3x0 h.g29.c2555 (neg2 b61) b35
  have b540 : ¬ v 540 := u3x0 h.g31.c2681 (neg2 b61) b5
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b272 : ¬ v 272 := u2x0 h.g14.c1269 b88
  have b267 : ¬ v 267 := u2x0 h.g14.c1255 b88
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b78 : ¬ v 78 := u23x0 (d14279 v h) (neg2 b29) b1 b327 b279 b10 (neg2 b21) b508 (neg2 b61) b373 (neg2 b27) b328 b280 b95 (neg2 b20) (neg2 b62) b272 b267 b252 b33 b5 (neg2 b6) (neg2 b84)
  have b26 : v 26 := u10x3 (d13384 v h) b99 b78 b18 (neg2 b21) b148 (neg2 b29) b153 (neg2 b74) (neg2 b73)
  have b4 : ¬ v 4 := u4x0 h.g2.c204 (neg2 b6) (neg2 b26) (neg2 b27)
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b63 : ¬ v 63 := u11x1 (d14153 v h) (neg2 b444) b10 b4 b543 b411 b8 b35 (neg2 b62) b507 (neg2 b69)
  exact u7x7 (d13534 v h) b63 b33 b9 b540 b373 b1 (neg2 b84)

theorem d14281 (v : Nat → Prop) (h : Inputs v) : v 1 ∨ v 327 ∨ v 279 ∨ v 153 ∨ v 543 ∨ v 411 ∨ v 10 ∨ ¬ v 21 ∨ ¬ v 444 ∨ ¬ v 27 ∨ v 35 ∨ v 8 ∨ v 18 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 5 ∨ ¬ v 6 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : ¬ v 1 := fun z => rejected (Or.inl z)
  have b327 : ¬ v 327 := fun z => rejected (Or.inr (Or.inl z))
  have b279 : ¬ v 279 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b540 : ¬ v 540 := u3x0 h.g31.c2681 (neg2 b61) b5
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b263 : ¬ v 263 := u2x0 h.g14.c1244 b95
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b70 : ¬ v 70 := u2x0 (d9093 v h) b5
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b29 : ¬ v 29 := u21x0 (d14280 v h) b1 b327 b279 b153 b543 b411 b10 (neg2 b21) (neg2 b444) b373 (neg2 b27) b35 b8 b18 (neg2 b20) (neg2 b62) b33 b5 (neg2 b6) (neg2 b69)
  have b63 : ¬ v 63 := u3x1 h.g27.c2430 (neg2 b476) b29
  have b81 : v 81 := u10x0 (d13779 v h) b29 (neg2 b27) b263 b88 b10 (neg2 b74) (neg2 b72) b253 (neg2 b6)
  have b9 : v 9 := u7x2 (d13534 v h) b63 b33 b540 b373 b1 (neg2 b84)
  have b7 : v 7 := u10x0 (d10540 v h) b280 (neg2 b81) (neg2 b62) b1 b70 b328 b279 b33 b327
  exact u4x4 h.g0.c47 (neg2 b7) (neg2 b9) (neg2 b20) (neg2 b21)

theorem d14282 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ ¬ v 21 ∨ ¬ v 444 ∨ ¬ v 27 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b35 : ¬ v 35 := u5x0 (d14272 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b476 : v 476 := u5x0 (d14093 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b18 : ¬ v 18 := u5x0 (d14238 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b5 : ¬ v 5 := u4x0 (d13879 v h) (neg2 b6) (neg2 b17) (neg2 b69)
  have b172 : ¬ v 172 := u3x0 h.g10.c899 (neg2 b84) b5
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b193 : v 193 := u5x1 (d8224 v h) b35 b172 b192 (neg2 b444)
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b508 : ¬ v 508 := u3x0 h.g29.c2555 (neg2 b61) b35
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b58 : ¬ v 58 := u5x0 (d14277 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b20 : v 20 := u5x0 (d14152 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b36 : ¬ v 36 := u20x0 (d14278 v h) b411 (neg2 b378) b149 b10 (neg2 b21) (neg2 b39) b508 b612 (neg2 b444) b59 (neg2 b38) (neg2 b102) b18 (neg2 b20) (neg2 b75) (neg2 b73) b33 b123 (neg2 b69)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b153 : ¬ v 153 := u2x0 h.g9.c817 (neg2 b94)
  have b279 : ¬ v 279 := u3x0 h.g15.c1323 (neg2 b94) b25
  have b327 : ¬ v 327 := u3x0 h.g19.c1695 (neg2 b94) b25
  have b1 : v 1 := u19x0 (d14281 v h) b327 b279 b153 b543 b411 b10 (neg2 b21) (neg2 b444) (neg2 b27) b35 b8 b18 (neg2 b20) (neg2 b476) b33 b5 (neg2 b6) (neg2 b69)
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b9 : ¬ v 9 := u4x1 h.g0.c32 (neg2 b1) (neg2 b17) (neg2 b21)
  have b63 : ¬ v 63 := u11x1 (d14153 v h) (neg2 b444) b10 b4 b543 b411 b8 b35 (neg2 b62) b507 (neg2 b69)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b299 : ¬ v 299 := u7x4 (d11693 v h) (neg2 b62) (neg2 b379) b10 b8 b4 (neg2 b85)
  have b347 : ¬ v 347 := u9x0 (d13386 v h) (neg2 b379) b10 b9 b373 b544 b4 (neg2 b137) (neg2 b69)
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  exact u4x4 (d10119 v h) b347 b509 b508 b507

theorem d14283 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 444 ∨ ¬ v 27 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b476 : v 476 := u5x0 (d14093 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b18 : ¬ v 18 := u5x0 (d14238 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b58 : ¬ v 58 := u5x0 (d14277 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b35 : ¬ v 35 := u5x0 (d14272 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b263 : ¬ v 263 := u2x0 h.g14.c1244 b95
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b5 : ¬ v 5 := u4x0 (d13879 v h) (neg2 b6) (neg2 b17) (neg2 b69)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b378 : ¬ v 378 := u8x0 (d14282 v h) (neg2 b21) (neg2 b444) (neg2 b27) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b78 : ¬ v 78 := u2x1 h.g27.c2403 b378
  have b81 : ¬ v 81 := u2x1 h.g27.c2406 b378
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b29 : v 29 := u10x1 (d13779 v h) b81 (neg2 b27) b263 b88 b10 (neg2 b74) (neg2 b72) b253 (neg2 b6)
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b30 : ¬ v 30 := u4x3 h.g4.c331 (neg2 b21) (neg2 b22) (neg2 b29)
  have b32 : ¬ v 32 := u4x3 h.g2.c214 (neg2 b6) (neg2 b16) (neg2 b27)
  have b117 : ¬ v 117 := u2x0 h.g7.c677 b30
  have b119 : ¬ v 119 := u2x0 h.g8.c683 b32
  exact u6x6 (d9793 v h) b58 (neg2 b74) b119 b117 b25 b118

theorem d14284 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ ¬ v 13 ∨ v 63 ∨ ¬ v 39 ∨ v 508 ∨ v 612 ∨ v 540 ∨ v 373 ∨ v 25 ∨ ¬ v 38 ∨ v 58 ∨ v 243 ∨ ¬ v 2 ∨ ¬ v 137 ∨ ¬ v 20 ∨ v 80 ∨ ¬ v 62 ∨ v 33 ∨ v 118 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b34 : ¬ v 34 := u4x2 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b39)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b9 : ¬ v 9 := u15x0 (d14276 v h) (neg2 b13) (neg2 b39) b508 b612 (neg2 b379) b411 (neg2 b378) (neg2 b102) b8 (neg2 b85) (neg2 b2) (neg2 b62) b507 b60
  have b98 : ¬ v 98 := u5x0 (d10004 v h) b9 b243 b242 b241
  have b1 : v 1 := u7x5 (d13534 v h) b63 b33 b9 b540 b373 (neg2 b84)
  have b119 : ¬ v 119 := u2x0 h.g8.c681 b98
  have b7 : ¬ v 7 := u4x1 h.g0.c31 (neg2 b1) (neg2 b17) (neg2 b20)
  have b101 : v 101 := u10x1 (d14253 v h) (neg2 b1) (neg2 b3) b217 (neg2 b20) (neg2 b72) (neg2 b57) b80 (neg2 b17) b212
  have b117 : v 117 := u6x3 (d9793 v h) b58 (neg2 b74) b119 b25 b118
  have b37 : v 37 := u11x4 (d12208 v h) b373 (neg2 b378) b7 (neg2 b137) b33 b612 b508 b34 (neg2 b102) (neg2 b69)
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b30 : v 30 := u2x1 h.g7.c677 (neg2 b117)
  exact u4x4 h.g5.c443 (neg2 b29) (neg2 b30) (neg2 b37) (neg2 b38)

theorem d14285 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ ¬ v 27 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b476 : v 476 := u5x0 (d14093 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b18 : ¬ v 18 := u5x0 (d14238 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b35 : ¬ v 35 := u5x0 (d14272 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b5 : ¬ v 5 := u4x0 (d13879 v h) (neg2 b6) (neg2 b17) (neg2 b69)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b58 : ¬ v 58 := u5x0 (d14277 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b263 : ¬ v 263 := u2x0 h.g14.c1244 b95
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b20 : v 20 := u5x0 (d14152 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b172 : ¬ v 172 := u3x0 h.g10.c899 (neg2 b84) b5
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b193 : v 193 := u5x1 (d8224 v h) b35 b172 b192 (neg2 b444)
  have b540 : ¬ v 540 := u3x0 h.g31.c2681 (neg2 b61) b5
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b508 : ¬ v 508 := u3x0 h.g29.c2555 (neg2 b61) b35
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b21 : ¬ v 21 := u7x0 (d14283 v h) (neg2 b444) (neg2 b27) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b178 : v 178 := u6x5 (d9832 v h) b79 (neg2 b57) b179 b177 b5
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b378 : ¬ v 378 := u21x0 (d14284 v h) (neg2 b13) b63 (neg2 b39) b508 b612 b540 b373 b25 (neg2 b38) b58 b243 (neg2 b2) (neg2 b137) (neg2 b20) b80 (neg2 b62) b33 b118 (neg2 b17) (neg2 b69)
  have b81 : ¬ v 81 := u2x1 h.g27.c2406 b378
  have b29 : ¬ v 29 := u10x5 (d14094 v h) b253 b81 b21 (neg2 b3) b8 b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b10 : v 10 := u10x5 (d13779 v h) b81 b29 (neg2 b27) b263 b88 (neg2 b74) (neg2 b72) b253 (neg2 b6)
  have b101 : ¬ v 101 := u4x0 (d10462 v h) b29 b243 b242
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b1 : ¬ v 1 := u10x0 (d14253 v h) b101 (neg2 b3) b217 (neg2 b20) (neg2 b72) (neg2 b57) b80 (neg2 b17) b212
  have b218 : v 218 := u6x2 (d9860 v h) b80 (neg2 b72) b219 b8 b217
  have b9 : v 9 := u7x2 (d13534 v h) b63 b33 b540 b373 b1 (neg2 b84)
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  exact u4x4 h.g0.c24 (neg2 b9) (neg2 b13) (neg2 b10) (neg2 b14)

theorem d14286 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b35 : ¬ v 35 := u5x0 (d14272 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b5 : ¬ v 5 := u4x0 (d13879 v h) (neg2 b6) (neg2 b17) (neg2 b69)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b476 : v 476 := u5x0 (d14093 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b58 : ¬ v 58 := u5x0 (d14277 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b18 : ¬ v 18 := u5x0 (d14238 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b20 : v 20 := u5x0 (d14152 v h) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b444 : ¬ v 444 := u6x0 (d14285 v h) (neg2 b27) b33 (neg2 b6) (neg2 b17) (neg2 b69)
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b79 : ¬ v 79 := u11x0 (d14102 v h) b35 b339 b291 b19 b443 (neg2 b102) b444 (neg2 b62) b5 (neg2 b84)
  have b411 : ¬ v 411 := u10x0 (d14126 v h) b35 b339 b291 b443 (neg2 b102) b444 (neg2 b62) b5 (neg2 b84)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b193 : v 193 := u6x2 (d9844 v h) b79 (neg2 b75) b194 b35 b192
  have b576 : v 576 := u10x7 (d13085 v h) b19 b443 b575 b411 b8 (neg2 b62) (neg2 b93) b444 b18
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b117 : v 117 := u6x3 (d9793 v h) b58 (neg2 b74) b119 b25 b118
  have b31 : v 31 := u3x2 h.g28.c2432 (neg2 b476) (neg2 b65)
  have b30 : v 30 := u2x1 h.g7.c677 (neg2 b117)
  exact u4x4 h.g5.c446 (neg2 b30) (neg2 b31) (neg2 b38) (neg2 b39)

end Cached8101.AsymSevenEight
