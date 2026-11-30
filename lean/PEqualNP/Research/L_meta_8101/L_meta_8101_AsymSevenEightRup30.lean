import PEqualNP.Research.L_meta_8101.L_meta_8101_AsymSevenEightRup29

namespace Cached8101.AsymSevenEight

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d14834 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 20 ∨ v 33 ∨ ¬ v 476 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b444 : ¬ v 444 := u6x0 (d14831 v h) (neg2 b20) b33 (neg2 b476) (neg2 b17) (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b25 : v 25 := u3x0 (d14794 v h) (neg2 b17) (neg2 b69)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b18 : v 18 := u5x0 (d14830 v h) b33 (neg2 b476) (neg2 b17) (neg2 b69)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b21 : ¬ v 21 := u10x0 (d14795 v h) b4 b8 b507 (neg2 b476) (neg2 b25) (neg2 b3) (neg2 b85) (neg2 b17) b60
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b26 : ¬ v 26 := u4x3 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b25)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b208 : ¬ v 208 := u9x0 (d14832 v h) b334 b286 b444 b26 b4 (neg2 b476) b6 (neg2 b69)
  have b63 : ¬ v 63 := u7x0 (d14833 v h) (neg2 b36) (neg2 b20) b33 (neg2 b476) (neg2 b17) (neg2 b69)
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b10 : v 10 := u9x1 (d14484 v h) b63 b4 (neg2 b62) b544 b507 b8 (neg2 b85) b60
  exact u4x4 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b25) (neg2 b29)

theorem d14835 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ v 33 ∨ ¬ v 476 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b18 : v 18 := u5x0 (d14830 v h) b33 (neg2 b476) (neg2 b17) (neg2 b69)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b475 : ¬ v 475 := u4x0 (d13466 v h) (neg2 b17) (neg2 b18) (neg2 b376)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b342 : ¬ v 342 := u2x0 h.g20.c1800 (neg2 b62)
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b294 : ¬ v 294 := u2x0 h.g16.c1428 (neg2 b62)
  have b25 : v 25 := u3x0 (d14794 v h) (neg2 b17) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b21 : ¬ v 21 := u10x0 (d14795 v h) b4 b8 b507 (neg2 b476) (neg2 b25) (neg2 b3) (neg2 b85) (neg2 b17) b60
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b444 : ¬ v 444 := u6x0 (d14831 v h) (neg2 b20) b33 (neg2 b476) (neg2 b17) (neg2 b69)
  have b36 : ¬ v 36 := u6x0 (d14834 v h) (neg2 b20) b33 (neg2 b476) (neg2 b17) (neg2 b69)
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b443 : v 443 := u13x3 (d13807 v h) b36 b444 b8 (neg2 b102) b343 b342 b295 b294 b475 (neg2 b18) (neg2 b20) (neg2 b69)
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b263 : ¬ v 263 := u2x0 h.g14.c1244 b95
  have b81 : ¬ v 81 := u2x1 h.g26.c2289 (neg2 b443)
  have b29 : ¬ v 29 := u11x3 (d14582 v h) b81 b253 b248 (neg2 b18) b21 (neg2 b476) b88 (neg2 b20) (neg2 b17) (neg2 b69)
  have b63 : v 63 := u9x1 (d14798 v h) b4 b263 b81 b8 b33 (neg2 b476) (neg2 b17) (neg2 b69)
  exact u3x3 h.g27.c2430 (neg2 b476) (neg2 b63) b29

theorem d14836 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 63 ∨ v 33 ∨ ¬ v 476 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b25 : v 25 := u3x0 (d14794 v h) (neg2 b17) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : ¬ v 20 := u5x0 (d14835 v h) b33 (neg2 b476) (neg2 b17) (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b25) (neg2 b29)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b18 : v 18 := u5x0 (d14830 v h) b33 (neg2 b476) (neg2 b17) (neg2 b69)
  have b87 : ¬ v 87 := u5x0 (d6976 v h) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b18)
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b352 : ¬ v 352 := u3x0 (d13653 v h) b208 (neg2 b69)
  have b348 : ¬ v 348 := u2x0 h.g21.c1845 (neg2 b62)
  have b21 : ¬ v 21 := u4x1 h.g3.c312 (neg2 b17) (neg2 b25) (neg2 b29)
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b349 : ¬ v 349 := u2x0 h.g21.c1857 (neg2 b63)
  have b347 : ¬ v 347 := u7x3 (d10095 v h) b10 (neg2 b85) b352 b349 b351 b348
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b543 : ¬ v 543 := u3x0 h.g31.c2712 (neg2 b376) b4
  have b32 : ¬ v 32 := u4x3 h.g3.c315 (neg2 b17) (neg2 b24) (neg2 b25)
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b411 : ¬ v 411 := u4x0 (d12819 v h) (neg2 b382) (neg2 b24) (neg2 b17)
  have b299 : ¬ v 299 := u7x4 (d11698 v h) (neg2 b63) b543 b411 b10 b4 (neg2 b85)
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b508 : v 508 := u4x2 (d10119 v h) b347 b509 b507
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b253 : v 253 := u6x5 (d9884 v h) b81 (neg2 b72) b254 b10 b252
  have b95 : v 95 := u2x1 h.g14.c1216 (neg2 b253)
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b59 : ¬ v 59 := u4x3 (d11740 v h) b33 b347 b509
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b540 : v 540 := u16x0 (d14096 v h) (neg2 b94) b15 b1 (neg2 b137) (neg2 b95) b16 b59 (neg2 b508) b543 b544 (neg2 b18) (neg2 b102) (neg2 b476) (neg2 b17) (neg2 b69)
  have b64 : ¬ v 64 := u5x0 (d14115 v h) (neg2 b27) (neg2 b35) (neg2 b508) (neg2 b476)
  exact u2x2 h.g31.c2677 (neg2 b540) b64

theorem d14837 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ v 33 ∨ ¬ v 476 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b18 : v 18 := u5x0 (d14830 v h) b33 (neg2 b476) (neg2 b17) (neg2 b69)
  have b87 : ¬ v 87 := u5x0 (d6976 v h) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b18)
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b20 : ¬ v 20 := u5x0 (d14835 v h) b33 (neg2 b476) (neg2 b17) (neg2 b69)
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b25 : v 25 := u3x0 (d14794 v h) (neg2 b17) (neg2 b69)
  have b32 : ¬ v 32 := u4x3 h.g3.c315 (neg2 b17) (neg2 b24) (neg2 b25)
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b411 : ¬ v 411 := u4x0 (d12819 v h) (neg2 b382) (neg2 b24) (neg2 b17)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b21 : ¬ v 21 := u4x1 h.g3.c312 (neg2 b17) (neg2 b25) (neg2 b29)
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b25) (neg2 b29)
  have b352 : ¬ v 352 := u3x0 (d13653 v h) b208 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b543 : ¬ v 543 := u3x0 h.g31.c2712 (neg2 b376) b4
  have b348 : ¬ v 348 := u2x0 h.g21.c1845 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b349 : ¬ v 349 := u2x0 h.g21.c1857 (neg2 b63)
  have b299 : ¬ v 299 := u7x4 (d11698 v h) (neg2 b63) b543 b411 b10 b4 (neg2 b85)
  have b347 : ¬ v 347 := u7x3 (d10095 v h) b10 (neg2 b85) b352 b349 b351 b348
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b59 : ¬ v 59 := u4x3 (d11740 v h) b33 b347 b509
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b94 : ¬ v 94 := u6x0 (d14836 v h) (neg2 b63) b33 (neg2 b476) (neg2 b17) (neg2 b69)
  have b8 : v 8 := u9x2 (d13633 v h) b87 b94 b80 (neg2 b73) (neg2 b72) (neg2 b3) b20 (neg2 b17)
  have b7 : v 7 := u10x1 (d13556 v h) b94 b20 (neg2 b73) (neg2 b57) b80 (neg2 b18) b222 (neg2 b2) b212
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b575 : v 575 := u12x2 (d14765 v h) (neg2 b7) (neg2 b8) b249 b254 b59 (neg2 b62) (neg2 b18) b33 b20 (neg2 b17) (neg2 b69)
  have b79 : v 79 := u13x0 (d14761 v h) b34 (neg2 b7) (neg2 b8) b249 b373 (neg2 b72) (neg2 b57) (neg2 b18) b33 b100 (neg2 b17) (neg2 b69)
  exact u2x2 h.g34.c3044 (neg2 b575) (neg2 b79)

theorem d14838 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 476 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b25 : v 25 := u3x0 (d14794 v h) (neg2 b17) (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b18 : v 18 := u5x0 (d14830 v h) b33 (neg2 b476) (neg2 b17) (neg2 b69)
  have b87 : ¬ v 87 := u5x0 (d6976 v h) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b18)
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b20 : ¬ v 20 := u5x0 (d14835 v h) b33 (neg2 b476) (neg2 b17) (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b21 : ¬ v 21 := u4x1 h.g3.c312 (neg2 b17) (neg2 b25) (neg2 b29)
  have b63 : ¬ v 63 := u5x0 (d14837 v h) b33 (neg2 b476) (neg2 b17) (neg2 b69)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b443 : ¬ v 443 := u3x0 h.g26.c2295 (neg2 b379) b21
  have b575 : ¬ v 575 := u3x0 h.g35.c3053 (neg2 b379) b21
  have b34 : v 34 := u9x3 (d13744 v h) b63 b21 b33 b443 b444 (neg2 b18) (neg2 b17) (neg2 b376)
  have b19 : v 19 := u9x4 (d13753 v h) b575 b21 b508 b576 b443 b444 b507 (neg2 b93)
  have b7 : ¬ v 7 := u4x1 h.g1.c93 (neg2 b2) (neg2 b34) (neg2 b36)
  have b27 : ¬ v 27 := u4x3 h.g3.c310 (neg2 b17) (neg2 b19) (neg2 b25)
  have b94 : v 94 := u10x0 (d13556 v h) b7 b20 (neg2 b73) (neg2 b57) b80 (neg2 b18) b222 (neg2 b2) b212
  exact u3x3 h.g10.c908 (neg2 b173) (neg2 b94) b27

theorem d14839 (v : Nat → Prop) (h : Inputs v) : v 14 ∨ ¬ v 20 ∨ ¬ v 476 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : ¬ v 14 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b25 : v 25 := u3x0 (d14794 v h) (neg2 b17) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b172 : ¬ v 172 := u3x0 h.g10.c900 (neg2 b85) b6
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b33 : v 33 := u4x0 (d14838 v h) (neg2 b476) (neg2 b17) (neg2 b69)
  have b36 : ¬ v 36 := u4x3 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b33)
  have b27 : v 27 := u4x2 (d8494 v h) (neg2 b62) b36 b172
  have b19 : ¬ v 19 := u4x1 h.g3.c310 (neg2 b17) (neg2 b25) (neg2 b27)
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b35 : ¬ v 35 := u4x3 h.g5.c422 (neg2 b25) (neg2 b27) (neg2 b33)
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b79 : ¬ v 79 := u9x4 (d10522 v h) b6 b288 (neg2 b93) b19 b336 b340 b292 (neg2 b85)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b183 : ¬ v 183 := u2x0 h.g11.c942 b14
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b184 : v 184 := u6x2 (d9836 v h) b79 (neg2 b72) b183 b182 b6
  have b219 : v 219 := u6x3 (d9860 v h) b80 (neg2 b72) b218 b8 b217
  have b100 : v 100 := u2x1 h.g11.c943 (neg2 b184)
  have b101 : v 101 := u2x1 h.g12.c1081 (neg2 b219)
  have b21 : v 21 := u5x1 (d10006 v h) (neg2 b100) b243 b242 b241
  have b29 : v 29 := u4x0 (d14810 v h) (neg2 b101) (neg2 b94) b242
  exact u4x4 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b25) (neg2 b29)

theorem d14840 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 476 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b33 : v 33 := u4x0 (d14838 v h) (neg2 b476) (neg2 b17) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b25 : v 25 := u3x0 (d14794 v h) (neg2 b17) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b172 : ¬ v 172 := u3x0 h.g10.c900 (neg2 b85) b6
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b36 : ¬ v 36 := u4x3 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b33)
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b27 : v 27 := u4x2 (d8494 v h) (neg2 b62) b36 b172
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b19 : ¬ v 19 := u4x1 h.g3.c310 (neg2 b17) (neg2 b25) (neg2 b27)
  have b35 : ¬ v 35 := u4x3 h.g5.c422 (neg2 b25) (neg2 b27) (neg2 b33)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b79 : ¬ v 79 := u9x4 (d10522 v h) b6 b288 (neg2 b93) b19 b336 b340 b292 (neg2 b85)
  have b14 : v 14 := u5x0 (d14839 v h) (neg2 b20) (neg2 b476) (neg2 b17) (neg2 b69)
  have b192 : v 192 := u9x6 (d13052 v h) (neg2 b33) (neg2 b14) b79 (neg2 b25) (neg2 b27) (neg2 b3) b194 (neg2 b75)
  have b39 : ¬ v 39 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b33)
  have b86 : v 86 := u2x1 h.g11.c965 (neg2 b192)
  have b228 : ¬ v 228 := u2x0 h.g12.c1108 b39
  have b18 : v 18 := u3x2 h.g8.c762 (neg2 b137) (neg2 b86)
  have b227 : v 227 := u6x4 (d9868 v h) b80 (neg2 b75) b36 b229 b228
  have b87 : ¬ v 87 := u5x0 (d6976 v h) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b18)
  exact u2x2 h.g12.c1103 (neg2 b227) b87

theorem d14841 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ ¬ v 476 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b33 : v 33 := u4x0 (d14838 v h) (neg2 b476) (neg2 b17) (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : ¬ v 20 := u4x0 (d14840 v h) (neg2 b476) (neg2 b17) (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b25 : v 25 := u3x0 (d14794 v h) (neg2 b17) (neg2 b69)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b257 : v 257 := u7x3 (d14828 v h) b8 b20 b18 (neg2 b476) (neg2 b17) (neg2 b69)
  have b24 : ¬ v 24 := u8x0 (d14827 v h) b8 b444 b576 b18 (neg2 b476) (neg2 b17) (neg2 b69)
  have b88 : v 88 := u2x1 h.g14.c1227 (neg2 b257)
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b26 : ¬ v 26 := u5x4 (d8799 v h) (neg2 b88) (neg2 b137) (neg2 b69) (neg2 b25)
  have b222 : v 222 := u6x5 (d9864 v h) b80 (neg2 b73) b224 b223 b20
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  exact u2x2 h.g12.c1089 (neg2 b222) b87

theorem d14842 (v : Nat → Prop) (h : Inputs v) : ¬ v 476 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b25 : v 25 := u3x0 (d14794 v h) (neg2 b17) (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b282 : ¬ v 282 := u2x0 h.g15.c1338 (neg2 b62)
  have b330 : ¬ v 330 := u2x0 h.g19.c1710 (neg2 b62)
  have b33 : v 33 := u4x0 (d14838 v h) (neg2 b476) (neg2 b17) (neg2 b69)
  have b20 : ¬ v 20 := u4x0 (d14840 v h) (neg2 b476) (neg2 b17) (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b18 : v 18 := u4x0 (d14841 v h) (neg2 b476) (neg2 b17) (neg2 b69)
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b87 : ¬ v 87 := u5x0 (d6976 v h) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b18)
  have b90 : ¬ v 90 := u5x0 (d11611 v h) (neg2 b69) (neg2 b137) (neg2 b17) (neg2 b18)
  have b26 : ¬ v 26 := u4x3 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b25)
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b94 : v 94 := u9x1 (d13633 v h) b87 b8 b80 (neg2 b73) (neg2 b72) (neg2 b3) b20 (neg2 b17)
  have b333 : ¬ v 333 := u3x0 h.g19.c1740 (neg2 b94) b26
  have b285 : ¬ v 285 := u3x0 h.g15.c1368 (neg2 b94) b26
  have b152 : v 152 := u10x1 (d14167 v h) (neg2 b94) b154 b334 b286 b26 b90 (neg2 b85) b4 (neg2 b62)
  have b78 : ¬ v 78 := u9x1 (d14246 v h) (neg2 b101) b26 b4 (neg2 b85) b333 b285 b330 b282
  have b30 : v 30 := u2x1 h.g9.c815 (neg2 b152)
  have b157 : v 157 := u6x4 (d9820 v h) b78 (neg2 b75) b158 b159 b34
  have b38 : ¬ v 38 := u4x3 h.g5.c425 (neg2 b25) (neg2 b30) (neg2 b33)
  exact u2x2 h.g9.c829 (neg2 b157) b38

theorem d14843 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ ¬ v 444 ∨ ¬ v 62 ∨ ¬ v 36 ∨ v 18 ∨ v 33 ∨ ¬ v 20 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b366 : ¬ v 366 := u2x0 h.g22.c1982 (neg2 b62)
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b342 : ¬ v 342 := u2x0 h.g20.c1800 (neg2 b62)
  have b318 : ¬ v 318 := u2x0 h.g18.c1610 (neg2 b62)
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b294 : ¬ v 294 := u2x0 h.g16.c1428 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b262 : ¬ v 262 := u2x0 h.g14.c1241 b88
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b25 : v 25 := u3x0 (d14794 v h) (neg2 b17) (neg2 b69)
  have b28 : ¬ v 28 := u4x3 h.g3.c311 (neg2 b17) (neg2 b20) (neg2 b25)
  have b476 : ¬ v 476 := u3x0 (d14842 v h) (neg2 b17) (neg2 b69)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b349 : ¬ v 349 := u2x0 h.g21.c1857 (neg2 b63)
  have b301 : ¬ v 301 := u2x0 h.g17.c1485 (neg2 b63)
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b29 : ¬ v 29 := u4x3 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b25)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b208 : v 208 := u3x0 (d14252 v h) b29 (neg2 b69)
  have b612 : ¬ v 612 := u3x0 h.g39.c3441 (neg2 b63) b37
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b263 : ¬ v 263 := u2x0 h.g14.c1245 (neg2 b94)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b297 : ¬ v 297 := u3x0 h.g16.c1458 (neg2 b94) b28
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b351 : ¬ v 351 := u3x0 h.g21.c1875 (neg2 b94) b29
  have b303 : ¬ v 303 := u3x0 h.g17.c1503 (neg2 b94) b29
  have b99 : ¬ v 99 := u11x0 (d14032 v h) b297 b345 b343 b342 b295 b294 b475 (neg2 b85) b8 b476
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b508 : v 508 := u11x4 (d14503 v h) b37 b303 b351 (neg2 b102) b301 b349 b10 (neg2 b61) b507 (neg2 b85)
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b159 : ¬ v 159 := u2x0 h.g9.c833 b99
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b378 : v 378 := u13x1 (d14651 v h) (neg2 b208) (neg2 b36) (neg2 b27) b159 b18 b476 b33 b8 (neg2 b20) b475 b92 (neg2 b69)
  have b264 : v 264 := u6x2 (d9893 v h) b81 (neg2 b74) b262 b29 b263
  have b95 : v 95 := u9x3 (d14823 v h) b81 b29 b10 b262 (neg2 b62) (neg2 b25) (neg2 b3) b252
  have b4 : v 4 := u8x5 (d13505 v h) b544 b8 (neg2 b378) b476 b475 (neg2 b85) b60
  have b32 : v 32 := u2x1 h.g14.c1249 (neg2 b264)
  have b123 : ¬ v 123 := u2x0 h.g8.c693 (neg2 b95)
  have b369 : ¬ v 369 := u5x0 (d14422 v h) (neg2 b95) (neg2 b36) (neg2 b20) (neg2 b93)
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b24 : ¬ v 24 := u4x1 h.g3.c315 (neg2 b17) (neg2 b25) (neg2 b32)
  have b16 : ¬ v 16 := u4x1 h.g2.c203 (neg2 b3) (neg2 b25) (neg2 b32)
  have b78 : v 78 := u16x0 (d14619 v h) b1 b149 b159 b124 b123 (neg2 b36) (neg2 b378) (neg2 b21) b18 b476 b33 (neg2 b20) b475 b92 (neg2 b69)
  have b321 : ¬ v 321 := u3x0 h.g18.c1639 (neg2 b93) b24
  have b367 : ¬ v 367 := u3x0 h.g22.c1996 (neg2 b78) b16
  have b319 : ¬ v 319 := u3x0 h.g18.c1624 (neg2 b78) b16
  have b365 : ¬ v 365 := u6x2 (d10113 v h) b16 (neg2 b85) b367 b366 b369
  have b317 : ¬ v 317 := u6x2 (d10057 v h) b16 (neg2 b85) b318 b319 b321
  have b614 : ¬ v 614 := u2x0 h.g39.c3452 b365
  exact u4x4 (d10271 v h) b317 b614 b612 (neg2 b102)

theorem d14844 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 63 ∨ v 580 ∨ v 475 ∨ v 507 ∨ v 28 ∨ v 476 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b208 : v 208 := u3x0 (d14252 v h) b29 (neg2 b69)
  have b579 : ¬ v 579 := u3x0 h.g35.c3094 (neg2 b379) b29
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  exact u9x9 (d5713 v h) b507 (neg2 b94) b579 b475 b580 b476 b63 b28 b29

theorem d14845 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ ¬ v 62 ∨ ¬ v 36 ∨ v 18 ∨ v 33 ∨ ¬ v 20 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b25 : v 25 := u3x0 (d14794 v h) (neg2 b17) (neg2 b69)
  have b28 : ¬ v 28 := u4x3 h.g3.c311 (neg2 b17) (neg2 b20) (neg2 b25)
  have b580 : ¬ v 580 := u3x0 h.g35.c3102 (neg2 b62) b28
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b476 : ¬ v 476 := u3x0 (d14842 v h) (neg2 b17) (neg2 b69)
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b63 : ¬ v 63 := u9x0 (d14843 v h) (neg2 b444) (neg2 b62) (neg2 b36) b18 b33 (neg2 b20) (neg2 b17) (neg2 b69)
  have b29 : v 29 := u8x0 (d14844 v h) b63 b580 b475 b507 b28 b476 (neg2 b69)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b25) (neg2 b29)
  have b21 : ¬ v 21 := u4x1 h.g3.c312 (neg2 b17) (neg2 b25) (neg2 b29)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b576 : v 576 := u11x1 (d14523 v h) b10 b63 b21 b476 b544 b507 b8 b475 (neg2 b17) (neg2 b69)
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b183 : v 183 := u6x3 (d9836 v h) b79 (neg2 b72) b184 b182 b6
  have b23 : v 23 := u3x2 h.g26.c2306 (neg2 b444) (neg2 b65)
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  exact u4x4 h.g2.c174 (neg2 b3) (neg2 b14) (neg2 b17) (neg2 b23)

theorem d14846 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 63 ∨ ¬ v 62 ∨ ¬ v 36 ∨ v 18 ∨ v 33 ∨ ¬ v 20 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b301 : ¬ v 301 := u2x0 h.g17.c1485 (neg2 b63)
  have b349 : ¬ v 349 := u2x0 h.g21.c1857 (neg2 b63)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b366 : ¬ v 366 := u2x0 h.g22.c1982 (neg2 b62)
  have b348 : ¬ v 348 := u2x0 h.g21.c1845 (neg2 b62)
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b342 : ¬ v 342 := u2x0 h.g20.c1800 (neg2 b62)
  have b318 : ¬ v 318 := u2x0 h.g18.c1610 (neg2 b62)
  have b300 : ¬ v 300 := u2x0 h.g17.c1473 (neg2 b62)
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b294 : ¬ v 294 := u2x0 h.g16.c1428 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b262 : ¬ v 262 := u2x0 h.g14.c1241 b88
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b25 : v 25 := u3x0 (d14794 v h) (neg2 b17) (neg2 b69)
  have b28 : ¬ v 28 := u4x3 h.g3.c311 (neg2 b17) (neg2 b20) (neg2 b25)
  have b476 : ¬ v 476 := u3x0 (d14842 v h) (neg2 b17) (neg2 b69)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b29 : ¬ v 29 := u4x3 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b25)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b208 : v 208 := u3x0 (d14252 v h) b29 (neg2 b69)
  have b612 : ¬ v 612 := u3x0 h.g39.c3441 (neg2 b63) b37
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b263 : ¬ v 263 := u2x0 h.g14.c1245 (neg2 b94)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b297 : ¬ v 297 := u3x0 h.g16.c1458 (neg2 b94) b28
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b351 : ¬ v 351 := u3x0 h.g21.c1875 (neg2 b94) b29
  have b303 : ¬ v 303 := u3x0 h.g17.c1503 (neg2 b94) b29
  have b99 : ¬ v 99 := u11x0 (d14032 v h) b297 b345 b343 b342 b295 b294 b475 (neg2 b85) b8 b476
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b159 : ¬ v 159 := u2x0 h.g9.c833 b99
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b378 : v 378 := u13x1 (d14651 v h) (neg2 b208) (neg2 b36) (neg2 b27) b159 b18 b476 b33 b8 (neg2 b20) b475 b92 (neg2 b69)
  have b299 : ¬ v 299 := u7x2 (d10037 v h) b10 (neg2 b85) b301 b300 b303 b304
  have b347 : ¬ v 347 := u7x3 (d10095 v h) b10 (neg2 b85) b352 b349 b351 b348
  have b4 : v 4 := u8x5 (d13505 v h) b544 b8 (neg2 b378) b476 b475 (neg2 b85) b60
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b508 : v 508 := u4x2 (d10119 v h) b347 b509 b507
  have b7 : v 7 := u7x0 (d14605 v h) (neg2 b378) b1 (neg2 b62) b476 b475 (neg2 b84)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b78 : v 78 := u11x3 (d14658 v h) (neg2 b62) b149 (neg2 b7) (neg2 b36) b159 b18 (neg2 b20) (neg2 b2) b158 b148
  have b264 : v 264 := u6x2 (d9893 v h) b81 (neg2 b74) b262 b29 b263
  have b95 : v 95 := u9x3 (d14823 v h) b81 b29 b10 b262 (neg2 b62) (neg2 b25) (neg2 b3) b252
  have b32 : v 32 := u2x1 h.g14.c1249 (neg2 b264)
  have b369 : ¬ v 369 := u5x0 (d14422 v h) (neg2 b95) (neg2 b36) (neg2 b20) (neg2 b93)
  have b24 : ¬ v 24 := u4x1 h.g3.c315 (neg2 b17) (neg2 b25) (neg2 b32)
  have b16 : ¬ v 16 := u4x1 h.g2.c203 (neg2 b3) (neg2 b25) (neg2 b32)
  have b321 : ¬ v 321 := u3x0 h.g18.c1639 (neg2 b93) b24
  have b367 : ¬ v 367 := u3x0 h.g22.c1996 (neg2 b78) b16
  have b319 : ¬ v 319 := u3x0 h.g18.c1624 (neg2 b78) b16
  have b365 : ¬ v 365 := u6x2 (d10113 v h) b16 (neg2 b85) b367 b366 b369
  have b317 : ¬ v 317 := u6x2 (d10057 v h) b16 (neg2 b85) b318 b319 b321
  have b614 : ¬ v 614 := u2x0 h.g39.c3452 b365
  exact u4x4 (d10271 v h) b317 b614 b612 (neg2 b102)

theorem d14847 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ v 159 ∨ v 576 ∨ v 444 ∨ ¬ v 36 ∨ v 18 ∨ v 33 ∨ ¬ v 20 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inl z))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b476 : ¬ v 476 := u3x0 (d14842 v h) (neg2 b17) (neg2 b69)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b411 : v 411 := u10x1 (d14682 v h) b576 (neg2 b208) (neg2 b27) b18 b476 b444 b8 b475 (neg2 b69)
  have b378 : v 378 := u13x1 (d14651 v h) (neg2 b208) (neg2 b36) (neg2 b27) b159 b18 b476 b33 b8 (neg2 b20) b475 b92 (neg2 b69)
  exact u3x3 h.g24.c2168 (neg2 b411) (neg2 b378) b8

theorem d14848 (v : Nat → Prop) (h : Inputs v) : v 10 ∨ v 304 ∨ v 508 ∨ v 352 ∨ v 351 ∨ v 303 ∨ v 301 ∨ v 349 ∨ ¬ v 62 ∨ v 507 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : ¬ v 10 := fun z => rejected (Or.inl z)
  have b304 : ¬ v 304 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b352 : ¬ v 352 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b303 : ¬ v 303 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b301 : ¬ v 301 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b349 : ¬ v 349 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b348 : ¬ v 348 := u2x0 h.g21.c1845 (neg2 b62)
  have b300 : ¬ v 300 := u2x0 h.g17.c1473 (neg2 b62)
  have b347 : ¬ v 347 := u7x3 (d10095 v h) b10 (neg2 b85) b352 b349 b351 b348
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b299 : ¬ v 299 := u7x2 (d10037 v h) b10 (neg2 b85) b301 b300 b303 b304
  exact u2x2 h.g29.c2560 (neg2 b509) b299

theorem d14849 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ ¬ v 62 ∨ ¬ v 36 ∨ v 18 ∨ v 33 ∨ ¬ v 20 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b444 : ¬ v 444 := u8x0 (d14845 v h) (neg2 b62) (neg2 b36) b18 b33 (neg2 b20) (neg2 b17) (neg2 b69)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b476 : ¬ v 476 := u3x0 (d14842 v h) (neg2 b17) (neg2 b69)
  have b25 : v 25 := u3x0 (d14794 v h) (neg2 b17) (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b349 : ¬ v 349 := u2x0 h.g21.c1857 (neg2 b63)
  have b301 : ¬ v 301 := u2x0 h.g17.c1485 (neg2 b63)
  have b21 : ¬ v 21 := u9x0 (d14846 v h) (neg2 b63) (neg2 b62) (neg2 b36) b18 b33 (neg2 b20) (neg2 b17) (neg2 b69)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b208 : ¬ v 208 := u10x0 (d14847 v h) b159 b576 b444 (neg2 b36) b18 b33 (neg2 b20) (neg2 b17) (neg2 b69)
  have b352 : ¬ v 352 := u3x0 (d13653 v h) b208 (neg2 b69)
  have b508 : ¬ v 508 := u6x2 (d10511 v h) b476 b475 b208 b207 b206
  have b304 : ¬ v 304 := u7x0 (d12715 v h) b207 (neg2 b36) b208 (neg2 b102) b242 (neg2 b69)
  have b10 : v 10 := u11x0 (d14848 v h) b304 b508 b352 b351 b303 b301 b349 (neg2 b62) b507 (neg2 b85)
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  exact u4x4 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b25) (neg2 b29)

theorem d14850 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ ¬ v 36 ∨ v 18 ∨ v 33 ∨ ¬ v 20 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b25 : v 25 := u3x0 (d14794 v h) (neg2 b17) (neg2 b69)
  have b28 : ¬ v 28 := u4x3 h.g3.c311 (neg2 b17) (neg2 b20) (neg2 b25)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b476 : ¬ v 476 := u3x0 (d14842 v h) (neg2 b17) (neg2 b69)
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b580 : ¬ v 580 := u3x0 h.g35.c3102 (neg2 b62) b28
  have b444 : ¬ v 444 := u8x0 (d14845 v h) (neg2 b62) (neg2 b36) b18 b33 (neg2 b20) (neg2 b17) (neg2 b69)
  have b63 : ¬ v 63 := u8x0 (d14849 v h) (neg2 b62) (neg2 b36) b18 b33 (neg2 b20) (neg2 b17) (neg2 b69)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b29 : v 29 := u8x0 (d14844 v h) b63 b580 b475 b507 b28 b476 (neg2 b69)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b25) (neg2 b29)
  have b21 : ¬ v 21 := u4x1 h.g3.c312 (neg2 b17) (neg2 b25) (neg2 b29)
  have b4 : v 4 := u10x0 (d14517 v h) b63 b10 b476 b544 b507 b8 b475 (neg2 b85) b60
  have b576 : v 576 := u11x1 (d14523 v h) b10 b63 b21 b476 b544 b507 b8 b475 (neg2 b17) (neg2 b69)
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b26 : ¬ v 26 := u4x3 h.g2.c197 (neg2 b3) (neg2 b4) (neg2 b25)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b79 : ¬ v 79 := u2x1 h.g35.c3057 (neg2 b576)
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b27 : v 27 := u8x2 (d14688 v h) b26 b411 b18 b476 b444 b475 b60
  have b183 : v 183 := u6x3 (d9836 v h) b79 (neg2 b72) b184 b182 b6
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b13 : ¬ v 13 := u4x1 h.g0.c12 (neg2 b2) (neg2 b4) (neg2 b14)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b373 : ¬ v 373 := u3x0 h.g23.c2054 (neg2 b65) b13
  have b540 : ¬ v 540 := u3x0 h.g31.c2684 (neg2 b65) b13
  have b5 : v 5 := u6x4 (d9832 v h) b79 (neg2 b57) b179 b177 b178
  have b9 : v 9 := u8x1 (d12961 v h) b33 (neg2 b379) b508 b540 b373 b1 (neg2 b84)
  exact u4x4 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b27) (neg2 b29)

theorem d14851 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ ¬ v 63 ∨ ¬ v 36 ∨ v 18 ∨ v 33 ∨ ¬ v 20 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b366 : ¬ v 366 := u2x0 h.g22.c1983 (neg2 b63)
  have b318 : ¬ v 318 := u2x0 h.g18.c1611 (neg2 b63)
  have b301 : ¬ v 301 := u2x0 h.g17.c1485 (neg2 b63)
  have b74 : v 74 := u2x0 h.g11.c1008 (neg2 b63)
  have b72 : v 72 := u2x0 h.g8.c732 (neg2 b63)
  have b349 : ¬ v 349 := u2x0 h.g21.c1857 (neg2 b63)
  have b62 : ¬ v 62 := u7x0 (d14850 v h) (neg2 b36) b18 b33 (neg2 b20) (neg2 b17) (neg2 b69)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b262 : ¬ v 262 := u2x0 h.g14.c1241 b88
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b476 : ¬ v 476 := u3x0 (d14842 v h) (neg2 b17) (neg2 b69)
  have b25 : v 25 := u3x0 (d14794 v h) (neg2 b17) (neg2 b69)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  have b544 : ¬ v 544 := u3x0 h.g31.c2722 (neg2 b61) b6
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b29 : ¬ v 29 := u4x3 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b25)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b4 : v 4 := u8x5 (d13505 v h) b544 b8 (neg2 b378) b476 b475 (neg2 b85) b60
  have b208 : v 208 := u3x0 (d14252 v h) b29 (neg2 b69)
  have b612 : ¬ v 612 := u3x0 h.g39.c3441 (neg2 b63) b37
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b263 : ¬ v 263 := u2x0 h.g14.c1245 (neg2 b94)
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b351 : ¬ v 351 := u3x0 h.g21.c1875 (neg2 b94) b29
  have b303 : ¬ v 303 := u3x0 h.g17.c1503 (neg2 b94) b29
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b508 : v 508 := u11x4 (d14503 v h) b37 b303 b351 (neg2 b102) b301 b349 b10 (neg2 b61) b507 (neg2 b85)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b264 : v 264 := u6x2 (d9893 v h) b81 (neg2 b74) b262 b29 b263
  have b32 : v 32 := u2x1 h.g14.c1249 (neg2 b264)
  have b24 : ¬ v 24 := u4x1 h.g3.c315 (neg2 b17) (neg2 b25) (neg2 b32)
  have b16 : ¬ v 16 := u4x1 h.g2.c203 (neg2 b3) (neg2 b25) (neg2 b32)
  have b321 : ¬ v 321 := u3x0 h.g18.c1639 (neg2 b93) b24
  have b369 : ¬ v 369 := u3x0 h.g22.c2011 (neg2 b93) b24
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b253 : v 253 := u6x5 (d9884 v h) b81 (neg2 b72) b254 b10 b252
  have b95 : v 95 := u2x1 h.g14.c1216 (neg2 b253)
  have b123 : ¬ v 123 := u2x0 h.g8.c693 (neg2 b95)
  have b78 : v 78 := u16x0 (d14619 v h) b1 b149 b159 b124 b123 (neg2 b36) (neg2 b378) (neg2 b21) b18 b476 b33 (neg2 b20) b475 b92 (neg2 b69)
  have b367 : ¬ v 367 := u3x0 h.g22.c1996 (neg2 b78) b16
  have b319 : ¬ v 319 := u3x0 h.g18.c1624 (neg2 b78) b16
  have b365 : ¬ v 365 := u6x2 (d10113 v h) b16 (neg2 b85) b367 b366 b369
  have b317 : ¬ v 317 := u6x2 (d10057 v h) b16 (neg2 b85) b318 b319 b321
  have b614 : ¬ v 614 := u2x0 h.g39.c3452 b365
  exact u4x4 (d10271 v h) b317 b614 b612 (neg2 b102)

theorem d14852 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 63 ∨ ¬ v 36 ∨ v 18 ∨ v 33 ∨ ¬ v 20 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b444 : ¬ v 444 := u8x0 (d14851 v h) (neg2 b63) (neg2 b36) b18 b33 (neg2 b20) (neg2 b17) (neg2 b69)
  have b366 : ¬ v 366 := u2x0 h.g22.c1983 (neg2 b63)
  have b318 : ¬ v 318 := u2x0 h.g18.c1611 (neg2 b63)
  have b301 : ¬ v 301 := u2x0 h.g17.c1485 (neg2 b63)
  have b300 : ¬ v 300 := u2x0 h.g17.c1474 (neg2 b63)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b74 : v 74 := u2x0 h.g11.c1008 (neg2 b63)
  have b73 : v 73 := u2x0 h.g10.c870 (neg2 b63)
  have b72 : v 72 := u2x0 h.g8.c732 (neg2 b63)
  have b348 : ¬ v 348 := u2x0 h.g21.c1846 (neg2 b63)
  have b349 : ¬ v 349 := u2x0 h.g21.c1857 (neg2 b63)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b62 : ¬ v 62 := u7x0 (d14850 v h) (neg2 b36) b18 b33 (neg2 b20) (neg2 b17) (neg2 b69)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b262 : ¬ v 262 := u2x0 h.g14.c1241 b88
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b476 : ¬ v 476 := u3x0 (d14842 v h) (neg2 b17) (neg2 b69)
  have b25 : v 25 := u3x0 (d14794 v h) (neg2 b17) (neg2 b69)
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b29 : ¬ v 29 := u4x3 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b25)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b208 : v 208 := u3x0 (d14252 v h) b29 (neg2 b69)
  have b612 : ¬ v 612 := u3x0 h.g39.c3441 (neg2 b63) b37
  have b4 : v 4 := u8x5 (d13505 v h) b544 b8 (neg2 b378) b476 b475 (neg2 b85) b60
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b263 : ¬ v 263 := u2x0 h.g14.c1245 (neg2 b94)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b351 : ¬ v 351 := u3x0 h.g21.c1875 (neg2 b94) b29
  have b303 : ¬ v 303 := u3x0 h.g17.c1503 (neg2 b94) b29
  have b576 : v 576 := u10x0 (d14682 v h) b411 (neg2 b208) (neg2 b27) b18 b476 b444 b8 b475 (neg2 b69)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b299 : ¬ v 299 := u7x2 (d10037 v h) b10 (neg2 b85) b301 b300 b303 b304
  have b347 : ¬ v 347 := u7x3 (d10095 v h) b10 (neg2 b85) b352 b349 b351 b348
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b508 : v 508 := u4x2 (d10119 v h) b347 b509 b507
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b264 : v 264 := u6x2 (d9893 v h) b81 (neg2 b74) b262 b29 b263
  have b32 : v 32 := u2x1 h.g14.c1249 (neg2 b264)
  have b24 : ¬ v 24 := u4x1 h.g3.c315 (neg2 b17) (neg2 b25) (neg2 b32)
  have b16 : ¬ v 16 := u4x1 h.g2.c203 (neg2 b3) (neg2 b25) (neg2 b32)
  have b321 : ¬ v 321 := u3x0 h.g18.c1639 (neg2 b93) b24
  have b369 : ¬ v 369 := u3x0 h.g22.c2011 (neg2 b93) b24
  have b184 : ¬ v 184 := u2x0 h.g11.c945 b16
  have b7 : v 7 := u12x4 (d14681 v h) (neg2 b576) b1 (neg2 b4) (neg2 b72) b62 b184 b475 b182 (neg2 b2) b6 (neg2 b84)
  have b78 : v 78 := u12x7 (d14035 v h) (neg2 b36) b159 b149 b158 (neg2 b20) (neg2 b75) (neg2 b73) (neg2 b7) (neg2 b2) b18 b148
  have b367 : ¬ v 367 := u3x0 h.g22.c1996 (neg2 b78) b16
  have b319 : ¬ v 319 := u3x0 h.g18.c1624 (neg2 b78) b16
  have b365 : ¬ v 365 := u6x2 (d10113 v h) b16 (neg2 b85) b367 b366 b369
  have b317 : ¬ v 317 := u6x2 (d10057 v h) b16 (neg2 b85) b318 b319 b321
  have b614 : ¬ v 614 := u2x0 h.g39.c3452 b365
  exact u4x4 (d10271 v h) b317 b614 b612 (neg2 b102)

theorem d14853 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ ¬ v 36 ∨ v 18 ∨ v 33 ∨ ¬ v 20 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b62 : ¬ v 62 := u7x0 (d14850 v h) (neg2 b36) b18 b33 (neg2 b20) (neg2 b17) (neg2 b69)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b476 : ¬ v 476 := u3x0 (d14842 v h) (neg2 b17) (neg2 b69)
  have b25 : v 25 := u3x0 (d14794 v h) (neg2 b17) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b444 : ¬ v 444 := u8x0 (d14851 v h) (neg2 b63) (neg2 b36) b18 b33 (neg2 b20) (neg2 b17) (neg2 b69)
  have b21 : ¬ v 21 := u8x0 (d14852 v h) (neg2 b63) (neg2 b36) b18 b33 (neg2 b20) (neg2 b17) (neg2 b69)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b19 : v 19 := u6x0 (d14728 v h) b411 b444 b576 b18 (neg2 b69)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b27 : ¬ v 27 := u4x3 h.g3.c310 (neg2 b17) (neg2 b19) (neg2 b25)
  have b208 : ¬ v 208 := u10x0 (d14847 v h) b159 b576 b444 (neg2 b36) b18 b33 (neg2 b20) (neg2 b17) (neg2 b69)
  have b26 : v 26 := u8x0 (d14688 v h) b411 b27 b18 b476 b444 b475 b60
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b25) (neg2 b26)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b25) (neg2 b29)
  have b544 : v 544 := u8x0 (d13505 v h) b8 (neg2 b378) b476 b475 b4 (neg2 b85) b60
  exact u3x3 h.g31.c2724 (neg2 b544) (neg2 b63) b10

theorem d14854 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ ¬ v 444 ∨ v 63 ∨ v 475 ∨ v 507 ∨ ¬ v 20 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b72 : v 72 := u2x0 h.g8.c730 (neg2 b61)
  have b25 : v 25 := u3x0 (d14794 v h) (neg2 b17) (neg2 b69)
  have b28 : ¬ v 28 := u4x3 h.g3.c311 (neg2 b17) (neg2 b20) (neg2 b25)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b476 : ¬ v 476 := u3x0 (d14842 v h) (neg2 b17) (neg2 b69)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b208 : v 208 := u3x0 (d14252 v h) b29 (neg2 b69)
  have b580 : v 580 := u8x2 (d14844 v h) b29 b63 b475 b507 b28 b476 (neg2 b69)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b80 : ¬ v 80 := u2x1 h.g35.c3098 (neg2 b580)
  have b65 : v 65 := u2x1 h.g35.c3097 (neg2 b580)
  have b101 : ¬ v 101 := u4x1 (d14810 v h) b29 (neg2 b94) b242
  have b23 : v 23 := u3x2 h.g26.c2306 (neg2 b444) (neg2 b65)
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b14 : ¬ v 14 := u4x1 h.g2.c174 (neg2 b3) (neg2 b17) (neg2 b23)
  have b218 : v 218 := u6x2 (d9860 v h) b80 (neg2 b72) b219 b8 b217
  exact u2x2 h.g12.c1080 (neg2 b218) b14

theorem d14855 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ v 63 ∨ v 475 ∨ v 507 ∨ ¬ v 20 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b476 : ¬ v 476 := u3x0 (d14842 v h) (neg2 b17) (neg2 b69)
  have b25 : v 25 := u3x0 (d14794 v h) (neg2 b17) (neg2 b69)
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b72 : v 72 := u2x0 h.g8.c730 (neg2 b61)
  have b544 : ¬ v 544 := u3x0 h.g31.c2722 (neg2 b61) b6
  have b29 : v 29 := u8x0 (d14854 v h) (neg2 b444) b63 b475 b507 (neg2 b20) (neg2 b17) (neg2 b69)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b25) (neg2 b29)
  have b21 : ¬ v 21 := u4x1 h.g3.c312 (neg2 b17) (neg2 b25) (neg2 b29)
  have b576 : v 576 := u11x1 (d14523 v h) b10 b63 b21 b476 b544 b507 b8 b475 (neg2 b17) (neg2 b69)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b23 : v 23 := u3x2 h.g26.c2306 (neg2 b444) (neg2 b65)
  have b183 : v 183 := u6x3 (d9836 v h) b79 (neg2 b72) b184 b182 b6
  have b14 : ¬ v 14 := u4x1 h.g2.c174 (neg2 b3) (neg2 b17) (neg2 b23)
  exact u2x2 h.g11.c942 (neg2 b183) b14

theorem d14856 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 29 ∨ ¬ v 36 ∨ v 18 ∨ v 33 ∨ ¬ v 20 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b208 : v 208 := u3x0 (d14252 v h) b29 (neg2 b69)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b101 : ¬ v 101 := u4x1 (d14810 v h) b29 (neg2 b94) b242
  have b476 : ¬ v 476 := u3x0 (d14842 v h) (neg2 b17) (neg2 b69)
  have b25 : v 25 := u3x0 (d14794 v h) (neg2 b17) (neg2 b69)
  have b28 : ¬ v 28 := u4x3 h.g3.c311 (neg2 b17) (neg2 b20) (neg2 b25)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b63 : ¬ v 63 := u7x0 (d14853 v h) (neg2 b36) b18 b33 (neg2 b20) (neg2 b17) (neg2 b69)
  have b580 : v 580 := u8x2 (d14844 v h) b29 b63 b475 b507 b28 b476 (neg2 b69)
  have b65 : v 65 := u2x1 h.g35.c3097 (neg2 b580)
  have b57 : v 57 := u2x0 h.g7.c596 (neg2 b65)
  have b80 : ¬ v 80 := u2x1 h.g35.c3098 (neg2 b580)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b72 : v 72 := u2x0 h.g8.c734 (neg2 b65)
  have b1 : ¬ v 1 := u10x0 (d14253 v h) b101 (neg2 b3) b217 (neg2 b20) (neg2 b72) (neg2 b57) b80 (neg2 b17) b212
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b19 : ¬ v 19 := u4x1 h.g3.c310 (neg2 b17) (neg2 b25) (neg2 b27)
  have b62 : ¬ v 62 := u7x0 (d14850 v h) (neg2 b36) b18 b33 (neg2 b20) (neg2 b17) (neg2 b69)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b7 : v 7 := u14x4 (d13830 v h) (neg2 b36) b476 (neg2 b378) (neg2 b208) b124 b33 b8 b1 b19 b4 b18 (neg2 b20) (neg2 b69)
  have b34 : v 34 := u12x1 (d13841 v h) (neg2 b378) (neg2 b36) (neg2 b208) b476 b159 b8 b19 b4 b18 (neg2 b20) (neg2 b69)
  exact u4x4 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b34) (neg2 b36)

theorem d14857 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 36 ∨ v 18 ∨ v 33 ∨ ¬ v 20 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b63 : ¬ v 63 := u7x0 (d14853 v h) (neg2 b36) b18 b33 (neg2 b20) (neg2 b17) (neg2 b69)
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b62 : ¬ v 62 := u7x0 (d14850 v h) (neg2 b36) b18 b33 (neg2 b20) (neg2 b17) (neg2 b69)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b25 : v 25 := u3x0 (d14794 v h) (neg2 b17) (neg2 b69)
  have b28 : ¬ v 28 := u4x3 h.g3.c311 (neg2 b17) (neg2 b20) (neg2 b25)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b476 : ¬ v 476 := u3x0 (d14842 v h) (neg2 b17) (neg2 b69)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b29 : ¬ v 29 := u4x3 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b25)
  have b208 : v 208 := u3x0 (d14252 v h) b29 (neg2 b69)
  have b580 : v 580 := u8x2 (d14844 v h) b29 b63 b475 b507 b28 b476 (neg2 b69)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b80 : ¬ v 80 := u2x1 h.g35.c3098 (neg2 b580)
  have b65 : v 65 := u2x1 h.g35.c3097 (neg2 b580)
  have b101 : ¬ v 101 := u4x1 (d14810 v h) b29 (neg2 b94) b242
  have b57 : v 57 := u2x0 h.g7.c596 (neg2 b65)
  have b72 : v 72 := u2x0 h.g8.c734 (neg2 b65)
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b1 : ¬ v 1 := u10x0 (d14253 v h) b101 (neg2 b3) b217 (neg2 b20) (neg2 b72) (neg2 b57) b80 (neg2 b17) b212
  have b218 : v 218 := u6x2 (d9860 v h) b80 (neg2 b72) b219 b8 b217
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b4 : v 4 := u8x0 (d14856 v h) b29 (neg2 b36) b18 b33 (neg2 b20) (neg2 b17) (neg2 b69)
  have b13 : ¬ v 13 := u4x1 h.g0.c12 (neg2 b2) (neg2 b4) (neg2 b14)
  have b7 : v 7 := u7x2 (d13608 v h) b13 (neg2 b65) b62 b1 b475 (neg2 b84)
  have b373 : ¬ v 373 := u3x0 h.g23.c2054 (neg2 b65) b13
  have b540 : ¬ v 540 := u3x0 h.g31.c2684 (neg2 b65) b13
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  exact u8x8 (d12961 v h) b33 b9 (neg2 b379) b508 b540 b373 b1 (neg2 b84)

theorem d14858 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 208 ∨ v 99 ∨ ¬ v 36 ∨ v 18 ∨ v 33 ∨ ¬ v 20 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b99 : ¬ v 99 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b63 : ¬ v 63 := u7x0 (d14853 v h) (neg2 b36) b18 b33 (neg2 b20) (neg2 b17) (neg2 b69)
  have b444 : ¬ v 444 := u7x0 (d14855 v h) b63 b475 b507 (neg2 b20) (neg2 b17) (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b21 : ¬ v 21 := u7x0 (d14857 v h) (neg2 b36) b18 b33 (neg2 b20) (neg2 b17) (neg2 b69)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b576 : v 576 := u10x2 (d14847 v h) (neg2 b208) b159 b444 (neg2 b36) b18 b33 (neg2 b20) (neg2 b17) (neg2 b69)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b74 : v 74 := u2x0 h.g11.c1010 (neg2 b65)
  have b25 : v 25 := u3x0 (d14794 v h) (neg2 b17) (neg2 b69)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b19 : ¬ v 19 := u4x1 h.g3.c310 (neg2 b17) (neg2 b25) (neg2 b27)
  have b154 : ¬ v 154 := u2x0 h.g9.c819 b99
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b62 : ¬ v 62 := u7x0 (d14850 v h) (neg2 b36) b18 b33 (neg2 b20) (neg2 b17) (neg2 b69)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b476 : ¬ v 476 := u3x0 (d14842 v h) (neg2 b17) (neg2 b69)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b544 : v 544 := u8x0 (d13505 v h) b8 (neg2 b378) b476 b475 b4 (neg2 b85) b60
  have b34 : v 34 := u12x1 (d13841 v h) (neg2 b378) (neg2 b36) (neg2 b208) b476 b159 b8 b19 b4 b18 (neg2 b20) (neg2 b69)
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b78 : ¬ v 78 := u2x1 h.g31.c2719 (neg2 b544)
  have b22 : v 22 := u3x2 h.g35.c3063 (neg2 b576) (neg2 b64)
  have b1 : v 1 := u18x0 (d14670 v h) (neg2 b34) b62 b78 b149 (neg2 b378) (neg2 b36) (neg2 b27) b124 b18 b476 b444 b33 b8 (neg2 b20) b475 (neg2 b2) (neg2 b69)
  have b30 : ¬ v 30 := u4x3 h.g3.c313 (neg2 b17) (neg2 b22) (neg2 b25)
  have b26 : ¬ v 26 := u4x3 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b25)
  have b152 : ¬ v 152 := u2x0 h.g9.c815 b30
  exact u6x6 (d9817 v h) b78 (neg2 b74) b154 b153 b152 b26

theorem d14859 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ ¬ v 29 ∨ ¬ v 36 ∨ v 18 ∨ v 33 ∨ ¬ v 20 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b21 : ¬ v 21 := u7x0 (d14857 v h) (neg2 b36) b18 b33 (neg2 b20) (neg2 b17) (neg2 b69)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b25 : v 25 := u3x0 (d14794 v h) (neg2 b17) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b25) (neg2 b29)
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b63 : ¬ v 63 := u7x0 (d14853 v h) (neg2 b36) b18 b33 (neg2 b20) (neg2 b17) (neg2 b69)
  have b444 : ¬ v 444 := u7x0 (d14855 v h) b63 b475 b507 (neg2 b20) (neg2 b17) (neg2 b69)
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b576 : v 576 := u10x2 (d14847 v h) (neg2 b208) b159 b444 (neg2 b36) b18 b33 (neg2 b20) (neg2 b17) (neg2 b69)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b79 : ¬ v 79 := u2x1 h.g35.c3057 (neg2 b576)
  have b57 : v 57 := u2x0 h.g7.c596 (neg2 b65)
  have b72 : v 72 := u2x0 h.g8.c734 (neg2 b65)
  have b183 : v 183 := u6x3 (d9836 v h) b79 (neg2 b72) b184 b182 b6
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b4 : v 4 := u9x0 (d14858 v h) (neg2 b208) b99 (neg2 b36) b18 b33 (neg2 b20) (neg2 b17) (neg2 b69)
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b13 : ¬ v 13 := u4x1 h.g0.c12 (neg2 b2) (neg2 b4) (neg2 b14)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b373 : ¬ v 373 := u3x0 h.g23.c2054 (neg2 b65) b13
  have b540 : ¬ v 540 := u3x0 h.g31.c2684 (neg2 b65) b13
  have b5 : v 5 := u6x4 (d9832 v h) b79 (neg2 b57) b179 b177 b178
  have b9 : v 9 := u8x1 (d12961 v h) b33 (neg2 b379) b508 b540 b373 b1 (neg2 b84)
  exact u4x4 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b27) (neg2 b29)

theorem d14860 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 99 ∨ ¬ v 36 ∨ v 18 ∨ v 33 ∨ ¬ v 20 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b99 : ¬ v 99 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b154 : ¬ v 154 := u2x0 h.g9.c819 b99
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b21 : ¬ v 21 := u7x0 (d14857 v h) (neg2 b36) b18 b33 (neg2 b20) (neg2 b17) (neg2 b69)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b63 : ¬ v 63 := u7x0 (d14853 v h) (neg2 b36) b18 b33 (neg2 b20) (neg2 b17) (neg2 b69)
  have b444 : ¬ v 444 := u7x0 (d14855 v h) b63 b475 b507 (neg2 b20) (neg2 b17) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b62 : ¬ v 62 := u7x0 (d14850 v h) (neg2 b36) b18 b33 (neg2 b20) (neg2 b17) (neg2 b69)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b25 : v 25 := u3x0 (d14794 v h) (neg2 b17) (neg2 b69)
  have b28 : ¬ v 28 := u4x3 h.g3.c311 (neg2 b17) (neg2 b20) (neg2 b25)
  have b476 : ¬ v 476 := u3x0 (d14842 v h) (neg2 b17) (neg2 b69)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b74 : v 74 := u4x0 (d9478 v h) b6 (neg2 b85) b4
  have b544 : v 544 := u8x0 (d13505 v h) b8 (neg2 b378) b476 b475 b4 (neg2 b85) b60
  have b294 : ¬ v 294 := u3x0 h.g16.c1436 (neg2 b74) b28
  have b342 : ¬ v 342 := u3x0 h.g20.c1808 (neg2 b74) b28
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b78 : ¬ v 78 := u2x1 h.g31.c2719 (neg2 b544)
  have b61 : ¬ v 61 := u3x1 h.g31.c2722 (neg2 b544) b6
  have b34 : v 34 := u9x5 (d14021 v h) (neg2 b544) b158 (neg2 b20) b159 b149 (neg2 b36) b18 b148
  have b57 : v 57 := u2x0 h.g7.c595 (neg2 b64)
  have b73 : v 73 := u2x0 h.g10.c871 (neg2 b64)
  have b75 : v 75 := u2x0 h.g13.c1147 (neg2 b64)
  have b7 : ¬ v 7 := u12x8 (d14035 v h) (neg2 b36) b159 b149 b158 (neg2 b20) (neg2 b75) (neg2 b73) b78 (neg2 b2) b18 b148
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b30 : ¬ v 30 := u4x3 h.g3.c313 (neg2 b17) (neg2 b22) (neg2 b25)
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b152 : ¬ v 152 := u2x0 h.g9.c815 b30
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  have b612 : ¬ v 612 := u3x0 h.g39.c3442 (neg2 b64) b38
  have b26 : v 26 := u6x5 (d9817 v h) b78 (neg2 b74) b154 b153 b152
  have b1 : ¬ v 1 := u4x0 h.g0.c57 (neg2 b2) (neg2 b25) (neg2 b26)
  have b27 : ¬ v 27 := u19x7 (d14673 v h) b7 b1 (neg2 b73) b78 b149 (neg2 b378) (neg2 b36) b159 b124 b18 b476 b444 b33 b8 (neg2 b20) b475 b92 (neg2 b69)
  have b19 : v 19 := u14x1 (d14649 v h) b7 b62 b411 (neg2 b378) b1 b27 b187 b18 b476 b444 b475 (neg2 b2) (neg2 b69)
  exact u24x24 (d14687 v h) (neg2 b19) b612 b122 (neg2 b377) b342 b294 (neg2 b75) (neg2 b73) (neg2 b57) (neg2 b34) (neg2 b74) b7 b27 b21 b187 b443 b476 b444 b33 b8 (neg2 b20) b475 b138 (neg2 b69)

theorem d14861 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 36 ∨ v 18 ∨ v 33 ∨ ¬ v 20 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b21 : ¬ v 21 := u7x0 (d14857 v h) (neg2 b36) b18 b33 (neg2 b20) (neg2 b17) (neg2 b69)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b63 : ¬ v 63 := u7x0 (d14853 v h) (neg2 b36) b18 b33 (neg2 b20) (neg2 b17) (neg2 b69)
  have b444 : ¬ v 444 := u7x0 (d14855 v h) b63 b475 b507 (neg2 b20) (neg2 b17) (neg2 b69)
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b62 : ¬ v 62 := u7x0 (d14850 v h) (neg2 b36) b18 b33 (neg2 b20) (neg2 b17) (neg2 b69)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b476 : ¬ v 476 := u3x0 (d14842 v h) (neg2 b17) (neg2 b69)
  have b25 : v 25 := u3x0 (d14794 v h) (neg2 b17) (neg2 b69)
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b25) (neg2 b29)
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b208 : ¬ v 208 := u8x0 (d14859 v h) (neg2 b29) (neg2 b36) b18 b33 (neg2 b20) (neg2 b17) (neg2 b69)
  have b352 : ¬ v 352 := u3x0 (d13653 v h) b208 (neg2 b69)
  have b304 : ¬ v 304 := u7x0 (d12715 v h) b207 (neg2 b36) b208 (neg2 b102) b242 (neg2 b69)
  have b4 : v 4 := u8x0 (d14860 v h) b99 (neg2 b36) b18 b33 (neg2 b20) (neg2 b17) (neg2 b69)
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b26 : ¬ v 26 := u4x3 h.g2.c197 (neg2 b3) (neg2 b4) (neg2 b25)
  have b27 : v 27 := u8x2 (d14688 v h) b26 b411 b18 b476 b444 b475 b60
  have b19 : ¬ v 19 := u4x1 h.g3.c310 (neg2 b17) (neg2 b25) (neg2 b27)
  have b576 : v 576 := u6x3 (d14728 v h) b19 b411 b444 b18 (neg2 b69)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b72 : v 72 := u2x0 h.g8.c734 (neg2 b65)
  have b73 : v 73 := u2x0 h.g10.c872 (neg2 b65)
  have b75 : v 75 := u2x0 h.g13.c1148 (neg2 b65)
  have b300 : ¬ v 300 := u2x0 h.g17.c1476 (neg2 b65)
  have b348 : ¬ v 348 := u2x0 h.g21.c1848 (neg2 b65)
  have b7 : v 7 := u12x4 (d14681 v h) (neg2 b576) b1 (neg2 b4) (neg2 b72) b62 b184 b475 b182 (neg2 b2) b6 (neg2 b84)
  have b78 : v 78 := u12x7 (d14035 v h) (neg2 b36) b159 b149 b158 (neg2 b20) (neg2 b75) (neg2 b73) (neg2 b7) (neg2 b2) b18 b148
  have b349 : ¬ v 349 := u3x0 h.g21.c1859 (neg2 b78) b10
  have b301 : ¬ v 301 := u3x0 h.g17.c1487 (neg2 b78) b10
  have b347 : ¬ v 347 := u7x3 (d10095 v h) b10 (neg2 b85) b352 b349 b351 b348
  have b299 : ¬ v 299 := u7x2 (d10037 v h) b10 (neg2 b85) b301 b300 b303 b304
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  exact u2x2 h.g29.c2560 (neg2 b509) b299

theorem d14862 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ v 18 ∨ v 33 ∨ ¬ v 20 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b25 : v 25 := u3x0 (d14794 v h) (neg2 b17) (neg2 b69)
  have b28 : ¬ v 28 := u4x3 h.g3.c311 (neg2 b17) (neg2 b20) (neg2 b25)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b476 : ¬ v 476 := u3x0 (d14842 v h) (neg2 b17) (neg2 b69)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b62 : ¬ v 62 := u7x0 (d14850 v h) (neg2 b36) b18 b33 (neg2 b20) (neg2 b17) (neg2 b69)
  have b63 : ¬ v 63 := u7x0 (d14853 v h) (neg2 b36) b18 b33 (neg2 b20) (neg2 b17) (neg2 b69)
  have b444 : ¬ v 444 := u7x0 (d14855 v h) b63 b475 b507 (neg2 b20) (neg2 b17) (neg2 b69)
  have b21 : ¬ v 21 := u7x0 (d14857 v h) (neg2 b36) b18 b33 (neg2 b20) (neg2 b17) (neg2 b69)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b29 : ¬ v 29 := u7x0 (d14861 v h) (neg2 b36) b18 b33 (neg2 b20) (neg2 b17) (neg2 b69)
  have b208 : v 208 := u3x0 (d14252 v h) b29 (neg2 b69)
  have b580 : v 580 := u8x2 (d14844 v h) b29 b63 b475 b507 b28 b476 (neg2 b69)
  have b4 : v 4 := u8x0 (d14856 v h) b29 (neg2 b36) b18 b33 (neg2 b20) (neg2 b17) (neg2 b69)
  have b101 : ¬ v 101 := u4x0 (d10462 v h) b29 b243 b242
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b576 : v 576 := u10x2 (d14847 v h) (neg2 b208) b159 b444 (neg2 b36) b18 b33 (neg2 b20) (neg2 b17) (neg2 b69)
  have b80 : ¬ v 80 := u2x1 h.g35.c3098 (neg2 b580)
  have b65 : v 65 := u2x1 h.g35.c3097 (neg2 b580)
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b79 : ¬ v 79 := u2x1 h.g35.c3057 (neg2 b576)
  have b57 : v 57 := u2x0 h.g7.c596 (neg2 b65)
  have b72 : v 72 := u2x0 h.g8.c734 (neg2 b65)
  have b73 : v 73 := u2x0 h.g10.c872 (neg2 b65)
  have b75 : v 75 := u2x0 h.g13.c1148 (neg2 b65)
  have b288 : ¬ v 288 := u2x0 h.g16.c1386 (neg2 b65)
  have b336 : ¬ v 336 := u2x0 h.g20.c1758 (neg2 b65)
  have b218 : v 218 := u6x2 (d9860 v h) b80 (neg2 b72) b219 b8 b217
  have b19 : ¬ v 19 := u4x1 h.g3.c310 (neg2 b17) (neg2 b25) (neg2 b27)
  have b7 : v 7 := u12x4 (d14681 v h) (neg2 b576) b1 (neg2 b4) (neg2 b72) b62 b184 b475 b182 (neg2 b2) b6 (neg2 b84)
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b13 : ¬ v 13 := u4x1 h.g0.c12 (neg2 b2) (neg2 b4) (neg2 b14)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b373 : ¬ v 373 := u3x0 h.g23.c2054 (neg2 b65) b13
  have b540 : ¬ v 540 := u3x0 h.g31.c2684 (neg2 b65) b13
  have b5 : v 5 := u6x4 (d9832 v h) b79 (neg2 b57) b179 b177 b178
  have b9 : v 9 := u7x2 (d13534 v h) b63 b33 b540 b373 b1 (neg2 b84)
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b10 : ¬ v 10 := u4x3 h.g0.c10 (neg2 b2) (neg2 b9) (neg2 b4)
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b78 : ¬ v 78 := u10x0 (d6357 v h) b444 b292 b340 (neg2 b93) (neg2 b85) b336 b288 b6 b19
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  exact u11x11 (d14007 v h) b78 b159 b149 (neg2 b75) (neg2 b73) b34 (neg2 b36) b158 (neg2 b20) b18 b148

theorem d14863 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ v 21 ∨ v 475 ∨ v 507 ∨ ¬ v 20 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  exact u7x7 (d14855 v h) (neg2 b444) b63 b475 b507 (neg2 b20) (neg2 b17) (neg2 b69)

theorem d14864 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 36 ∨ v 18 ∨ v 507 ∨ ¬ v 20 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b476 : ¬ v 476 := u3x0 (d14842 v h) (neg2 b17) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b25 : v 25 := u3x0 (d14794 v h) (neg2 b17) (neg2 b69)
  have b28 : ¬ v 28 := u4x3 h.g3.c311 (neg2 b17) (neg2 b20) (neg2 b25)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b297 : ¬ v 297 := u3x0 h.g16.c1458 (neg2 b94) b28
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b62 : ¬ v 62 := u9x0 (d14677 v h) b297 b345 b298 b346 b476 b8 b475 (neg2 b85)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b25) (neg2 b29)
  have b21 : ¬ v 21 := u4x1 h.g3.c312 (neg2 b17) (neg2 b25) (neg2 b29)
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b154 : ¬ v 154 := u2x0 h.g9.c819 b99
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b444 : ¬ v 444 := u7x0 (d14863 v h) b21 b475 b507 (neg2 b20) (neg2 b17) (neg2 b69)
  have b576 : v 576 := u10x0 (d14682 v h) b411 (neg2 b208) (neg2 b27) b18 b476 b444 b8 b475 (neg2 b69)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b79 : ¬ v 79 := u2x1 h.g35.c3057 (neg2 b576)
  have b63 : ¬ v 63 := u3x1 h.g35.c3062 (neg2 b576) b21
  have b57 : v 57 := u2x0 h.g7.c596 (neg2 b65)
  have b73 : v 73 := u2x0 h.g10.c872 (neg2 b65)
  have b74 : v 74 := u2x0 h.g11.c1010 (neg2 b65)
  have b75 : v 75 := u2x0 h.g13.c1148 (neg2 b65)
  have b294 : ¬ v 294 := u2x0 h.g16.c1431 (neg2 b65)
  have b342 : ¬ v 342 := u2x0 h.g20.c1803 (neg2 b65)
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b78 : ¬ v 78 := u11x0 (d14515 v h) b297 b345 b298 b346 b476 b342 b294 b8 b475 (neg2 b85)
  have b34 : v 34 := u9x1 (d13517 v h) b36 b508 (neg2 b378) b8 b476 b475 b507 b60
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b30 : ¬ v 30 := u4x3 h.g3.c313 (neg2 b17) (neg2 b22) (neg2 b25)
  have b152 : ¬ v 152 := u2x0 h.g9.c815 b30
  have b26 : v 26 := u6x5 (d9817 v h) b78 (neg2 b74) b154 b153 b152
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b13 : ¬ v 13 := u9x1 (d12501 v h) (neg2 b34) b79 (neg2 b26) (neg2 b27) b192 (neg2 b2) b194 (neg2 b75)
  have b178 : v 178 := u6x5 (d9832 v h) b79 (neg2 b57) b179 b177 b5
  exact u2x2 h.g10.c928 (neg2 b178) b13

theorem d14865 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ v 298 ∨ v 346 ∨ v 297 ∨ v 243 ∨ v 345 ∨ v 18 ∨ v 507 ∨ ¬ v 20 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b298 : ¬ v 298 := fun z => rejected (Or.inr (Or.inl z))
  have b346 : ¬ v 346 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b297 : ¬ v 297 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b476 : ¬ v 476 := u3x0 (d14842 v h) (neg2 b17) (neg2 b69)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b62 : ¬ v 62 := u9x0 (d14677 v h) b297 b345 b298 b346 b476 b8 b475 (neg2 b85)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b25 : v 25 := u3x0 (d14794 v h) (neg2 b17) (neg2 b69)
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b21 : v 21 := u7x1 (d14863 v h) (neg2 b444) b475 b507 (neg2 b20) (neg2 b17) (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b74 : v 74 := u2x0 h.g11.c1006 (neg2 b61)
  have b294 : ¬ v 294 := u2x0 h.g16.c1427 (neg2 b61)
  have b342 : ¬ v 342 := u2x0 h.g20.c1799 (neg2 b61)
  have b544 : ¬ v 544 := u3x0 h.g31.c2722 (neg2 b61) b6
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b78 : ¬ v 78 := u11x0 (d14515 v h) b297 b345 b298 b346 b476 b342 b294 b8 b475 (neg2 b85)
  have b4 : v 4 := u8x5 (d13505 v h) b544 b8 (neg2 b378) b476 b475 (neg2 b85) b60
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b26 : ¬ v 26 := u4x3 h.g2.c197 (neg2 b3) (neg2 b4) (neg2 b25)
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b154 : ¬ v 154 := u2x0 h.g9.c819 b99
  have b152 : v 152 := u6x4 (d9817 v h) b78 (neg2 b74) b154 b153 b26
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  have b30 : v 30 := u2x1 h.g9.c815 (neg2 b152)
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  exact u4x4 h.g3.c313 (neg2 b17) (neg2 b22) (neg2 b25) (neg2 b30)

theorem d14866 (v : Nat → Prop) (h : Inputs v) : v 10 ∨ v 78 ∨ ¬ v 74 ∨ ¬ v 73 ∨ v 29 ∨ ¬ v 378 ∨ v 243 ∨ v 18 ∨ v 507 ∨ ¬ v 20 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : ¬ v 10 := fun z => rejected (Or.inl z)
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b25 : v 25 := u3x0 (d14794 v h) (neg2 b17) (neg2 b69)
  have b28 : ¬ v 28 := u4x3 h.g3.c311 (neg2 b17) (neg2 b20) (neg2 b25)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b476 : ¬ v 476 := u3x0 (d14842 v h) (neg2 b17) (neg2 b69)
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b154 : ¬ v 154 := u2x0 h.g9.c819 b99
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b30 : ¬ v 30 := u4x3 h.g3.c313 (neg2 b17) (neg2 b22) (neg2 b25)
  have b152 : ¬ v 152 := u2x0 h.g9.c815 b30
  have b26 : v 26 := u6x5 (d9817 v h) b78 (neg2 b74) b154 b153 b152
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b25) (neg2 b26)
  have b544 : v 544 := u8x0 (d13505 v h) b8 (neg2 b378) b476 b475 b4 (neg2 b85) b60
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b63 : ¬ v 63 := u3x1 h.g31.c2724 (neg2 b544) b10
  have b580 : ¬ v 580 := u3x0 h.g35.c3104 (neg2 b64) b30
  exact u8x8 (d14844 v h) b29 b63 b580 b475 b507 b28 b476 (neg2 b69)

theorem d14867 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ ¬ v 580 ∨ ¬ v 576 ∨ ¬ v 25 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b580 : v 580 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b576 : v 576 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b22 : v 22 := u3x2 h.g35.c3063 (neg2 b576) (neg2 b64)
  have b30 : v 30 := u3x2 h.g35.c3104 (neg2 b580) (neg2 b64)
  exact u4x4 h.g3.c313 (neg2 b17) (neg2 b22) (neg2 b25) (neg2 b30)

theorem d14868 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 33 ∨ ¬ v 20 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b25 : v 25 := u3x0 (d14794 v h) (neg2 b17) (neg2 b69)
  have b28 : ¬ v 28 := u4x3 h.g3.c311 (neg2 b17) (neg2 b20) (neg2 b25)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b476 : ¬ v 476 := u3x0 (d14842 v h) (neg2 b17) (neg2 b69)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b36 : ¬ v 36 := u6x0 (d14862 v h) b18 b33 (neg2 b20) (neg2 b17) (neg2 b69)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b297 : ¬ v 297 := u3x0 h.g16.c1458 (neg2 b94) b28
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b62 : ¬ v 62 := u9x0 (d14677 v h) b297 b345 b298 b346 b476 b8 b475 (neg2 b85)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b29 : ¬ v 29 := u7x0 (d14864 v h) b36 b18 b507 (neg2 b20) (neg2 b17) (neg2 b69)
  have b101 : ¬ v 101 := u4x0 (d10462 v h) b29 b243 b242
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b444 : ¬ v 444 := u11x0 (d14865 v h) b298 b346 b297 b243 b345 b18 b507 (neg2 b20) (neg2 b17) (neg2 b69)
  have b576 : v 576 := u10x0 (d14682 v h) b411 (neg2 b208) (neg2 b27) b18 b476 b444 b8 b475 (neg2 b69)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b57 : v 57 := u2x0 h.g7.c596 (neg2 b65)
  have b72 : v 72 := u2x0 h.g8.c734 (neg2 b65)
  have b73 : v 73 := u2x0 h.g10.c872 (neg2 b65)
  have b74 : v 74 := u2x0 h.g11.c1010 (neg2 b65)
  have b294 : ¬ v 294 := u2x0 h.g16.c1431 (neg2 b65)
  have b342 : ¬ v 342 := u2x0 h.g20.c1803 (neg2 b65)
  have b80 : ¬ v 80 := u12x0 (d13877 v h) b28 b476 b298 b346 b297 b475 b345 b294 b342 b8 (neg2 b85)
  have b78 : ¬ v 78 := u11x0 (d14515 v h) b297 b345 b298 b346 b476 b342 b294 b8 b475 (neg2 b85)
  have b1 : ¬ v 1 := u10x0 (d14253 v h) b101 (neg2 b3) b217 (neg2 b20) (neg2 b72) (neg2 b57) b80 (neg2 b17) b212
  have b218 : v 218 := u6x2 (d9860 v h) b80 (neg2 b72) b219 b8 b217
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b10 : v 10 := u12x0 (d14866 v h) b78 (neg2 b74) (neg2 b73) b29 (neg2 b378) b243 b18 b507 (neg2 b20) (neg2 b17) (neg2 b69)
  have b21 : ¬ v 21 := u4x3 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b17)
  have b63 : ¬ v 63 := u3x1 h.g35.c3062 (neg2 b576) b21
  have b580 : v 580 := u8x2 (d14844 v h) b29 b63 b475 b507 b28 b476 (neg2 b69)
  have b64 : ¬ v 64 := u5x0 (d14867 v h) (neg2 b580) (neg2 b576) (neg2 b25) (neg2 b17)
  have b540 : ¬ v 540 := u2x0 h.g31.c2677 b64
  have b544 : ¬ v 544 := u2x0 h.g31.c2718 b64
  have b4 : v 4 := u8x5 (d13505 v h) b544 b8 (neg2 b378) b476 b475 (neg2 b85) b60
  have b13 : ¬ v 13 := u4x1 h.g0.c12 (neg2 b2) (neg2 b4) (neg2 b14)
  have b9 : ¬ v 9 := u4x1 h.g0.c10 (neg2 b2) (neg2 b4) (neg2 b10)
  have b373 : ¬ v 373 := u3x0 h.g23.c2054 (neg2 b65) b13
  exact u7x7 (d13534 v h) b63 b33 b9 b540 b373 b1 (neg2 b84)

theorem d14869 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ ¬ v 27 ∨ ¬ v 29 ∨ v 34 ∨ v 26 ∨ v 4 ∨ v 475 ∨ v 257 ∨ v 8 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b257 : ¬ v 257 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b25 : v 25 := u3x0 (d14794 v h) (neg2 b17) (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b25) (neg2 b29)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b21 : ¬ v 21 := u4x1 h.g3.c312 (neg2 b17) (neg2 b25) (neg2 b29)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b154 : ¬ v 154 := u2x0 h.g9.c819 b99
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b476 : ¬ v 476 := u3x0 (d14842 v h) (neg2 b17) (neg2 b69)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b72 : v 72 := u2x0 h.g8.c732 (neg2 b63)
  have b73 : v 73 := u2x0 h.g10.c870 (neg2 b63)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b378 : ¬ v 378 := u8x2 (d13505 v h) b544 b8 b476 b475 b4 (neg2 b85) b60
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b78 : ¬ v 78 := u2x1 h.g27.c2403 b378
  have b81 : ¬ v 81 := u2x1 h.g27.c2406 b378
  have b35 : ¬ v 35 := u9x1 (d14553 v h) b78 b26 b34 b154 b159 (neg2 b27) (neg2 b62) b92
  have b259 : v 259 := u6x2 (d9888 v h) b81 (neg2 b73) b21 b257 b258
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  exact u2x2 h.g14.c1221 (neg2 b254) b16

theorem d14870 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ v 444 ∨ v 21 ∨ ¬ v 36 ∨ ¬ v 18 ∨ ¬ v 20 ∨ ¬ v 17 ∨ ¬ v 376 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b443 : v 443 := u9x3 (d13809 v h) (neg2 b36) b444 b63 b21 (neg2 b18) (neg2 b20) (neg2 b17) (neg2 b376)
  exact u3x3 h.g26.c2295 (neg2 b443) (neg2 b379) b21

theorem d14871 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 36 ∨ v 33 ∨ ¬ v 20 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b18 : v 18 := u5x0 (d14868 v h) b33 (neg2 b20) (neg2 b17) (neg2 b69)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b25 : v 25 := u3x0 (d14794 v h) (neg2 b17) (neg2 b69)
  have b26 : ¬ v 26 := u4x3 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b25)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b475 : ¬ v 475 := u4x0 (d13466 v h) (neg2 b17) (neg2 b18) (neg2 b376)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b476 : ¬ v 476 := u3x0 (d14842 v h) (neg2 b17) (neg2 b69)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b25) (neg2 b29)
  have b21 : ¬ v 21 := u4x1 h.g3.c312 (neg2 b17) (neg2 b25) (neg2 b29)
  have b444 : ¬ v 444 := u7x0 (d14863 v h) b21 b475 b507 (neg2 b20) (neg2 b17) (neg2 b69)
  have b63 : v 63 := u8x0 (d14870 v h) b444 b21 (neg2 b36) (neg2 b18) (neg2 b20) (neg2 b17) (neg2 b376)
  have b57 : v 57 := u2x0 h.g7.c594 (neg2 b63)
  have b73 : v 73 := u2x0 h.g10.c870 (neg2 b63)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b27 : ¬ v 27 := u11x1 (d14869 v h) (neg2 b63) (neg2 b29) b34 b26 b4 b475 b257 b8 (neg2 b17) (neg2 b69)
  have b378 : ¬ v 378 := u8x2 (d13505 v h) b544 b8 b476 b475 b4 (neg2 b85) b60
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b80 : ¬ v 80 := u2x1 h.g27.c2405 b378
  have b81 : ¬ v 81 := u2x1 h.g27.c2406 b378
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b259 : v 259 := u6x2 (d9888 v h) b81 (neg2 b73) b21 b257 b258
  have b24 : ¬ v 24 := u8x2 (d14226 v h) (neg2 b2) b213 (neg2 b18) (neg2 b20) (neg2 b57) b80 b212
  exact u2x2 h.g14.c1235 (neg2 b259) b24

theorem d14872 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 36 ∨ v 33 ∨ ¬ v 20 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b29 : ¬ v 29 := u6x0 (d14871 v h) (neg2 b36) b33 (neg2 b20) (neg2 b17) (neg2 b69)
  have b208 : v 208 := u3x0 (d14252 v h) b29 (neg2 b69)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b18 : v 18 := u5x0 (d14868 v h) b33 (neg2 b20) (neg2 b17) (neg2 b69)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b25 : v 25 := u3x0 (d14794 v h) (neg2 b17) (neg2 b69)
  have b26 : ¬ v 26 := u4x3 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b25)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b476 : ¬ v 476 := u3x0 (d14842 v h) (neg2 b17) (neg2 b69)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b378 : ¬ v 378 := u10x3 (d13902 v h) (neg2 b2) (neg2 b21) b34 b7 (neg2 b18) b476 b33 (neg2 b17) (neg2 b69)
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b78 : ¬ v 78 := u2x1 h.g27.c2403 b378
  have b95 : v 95 := u8x0 (d14693 v h) (neg2 b21) b378 (neg2 b18) b507 (neg2 b20) (neg2 b17) (neg2 b69)
  have b154 : ¬ v 154 := u2x0 h.g9.c819 b99
  have b35 : ¬ v 35 := u9x1 (d14553 v h) b78 b26 b34 b154 b159 (neg2 b27) (neg2 b62) b92
  exact u3x3 h.g10.c909 (neg2 b173) (neg2 b95) b35

theorem d14874 (v : Nat → Prop) (h : Inputs v) : v 81 ∨ ¬ v 73 ∨ v 21 ∨ v 263 ∨ v 29 ∨ ¬ v 74 ∨ v 262 ∨ v 257 ∨ ¬ v 25 ∨ ¬ v 17 ∨ v 258 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : ¬ v 81 := fun z => rejected (Or.inl z)
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b263 : ¬ v 263 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b262 : ¬ v 262 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b257 : ¬ v 257 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b258 : ¬ v 258 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b259 : v 259 := u6x2 (d9888 v h) b81 (neg2 b73) b21 b257 b258
  have b264 : v 264 := u6x2 (d9893 v h) b81 (neg2 b74) b262 b29 b263
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b32 : v 32 := u2x1 h.g14.c1249 (neg2 b264)
  exact u4x4 h.g3.c315 (neg2 b17) (neg2 b24) (neg2 b25) (neg2 b32)

theorem d14875 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ v 33 ∨ ¬ v 20 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b18 : v 18 := u5x0 (d14868 v h) b33 (neg2 b20) (neg2 b17) (neg2 b69)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b74 : v 74 := u4x0 (d9478 v h) b6 (neg2 b85) b4
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b475 : ¬ v 475 := u4x0 (d13466 v h) (neg2 b17) (neg2 b18) (neg2 b376)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b262 : ¬ v 262 := u2x0 h.g14.c1241 b88
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b25 : v 25 := u3x0 (d14794 v h) (neg2 b17) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b29 : ¬ v 29 := u6x0 (d14871 v h) (neg2 b36) b33 (neg2 b20) (neg2 b17) (neg2 b69)
  have b208 : v 208 := u3x0 (d14252 v h) b29 (neg2 b69)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b263 : ¬ v 263 := u2x0 h.g14.c1245 (neg2 b94)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b19 : ¬ v 19 := u4x1 h.g3.c310 (neg2 b17) (neg2 b25) (neg2 b27)
  have b21 : ¬ v 21 := u6x0 (d14872 v h) (neg2 b36) b33 (neg2 b20) (neg2 b17) (neg2 b69)
  have b444 : ¬ v 444 := u7x0 (d14863 v h) b21 b475 b507 (neg2 b20) (neg2 b17) (neg2 b69)
  have b63 : v 63 := u8x0 (d14870 v h) b444 b21 (neg2 b36) (neg2 b18) (neg2 b20) (neg2 b17) (neg2 b376)
  have b73 : v 73 := u2x0 h.g10.c870 (neg2 b63)
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b81 : v 81 := u11x0 (d14874 v h) (neg2 b73) b21 b263 b29 (neg2 b74) b262 b257 (neg2 b25) (neg2 b17) b258
  have b575 : ¬ v 575 := u2x0 h.g34.c3046 (neg2 b81)
  have b443 : ¬ v 443 := u2x0 h.g26.c2289 (neg2 b81)
  have b508 : ¬ v 508 := u2x0 h.g29.c2552 (neg2 b81)
  exact u9x9 (d13753 v h) b575 b21 b508 b576 b19 b443 b444 b507 (neg2 b93)

theorem d14876 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 20 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b25 : v 25 := u3x0 (d14794 v h) (neg2 b17) (neg2 b69)
  have b28 : ¬ v 28 := u4x3 h.g3.c311 (neg2 b17) (neg2 b20) (neg2 b25)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b476 : ¬ v 476 := u3x0 (d14842 v h) (neg2 b17) (neg2 b69)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b18 : v 18 := u5x0 (d14868 v h) b33 (neg2 b20) (neg2 b17) (neg2 b69)
  have b475 : ¬ v 475 := u4x0 (d13466 v h) (neg2 b17) (neg2 b18) (neg2 b376)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b74 : v 74 := u4x0 (d9478 v h) b6 (neg2 b85) b4
  have b294 : ¬ v 294 := u3x0 h.g16.c1436 (neg2 b74) b28
  have b342 : ¬ v 342 := u3x0 h.g20.c1808 (neg2 b74) b28
  have b36 : ¬ v 36 := u5x0 (d14875 v h) b33 (neg2 b20) (neg2 b17) (neg2 b69)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b91 : ¬ v 91 := u3x1 h.g12.c1044 (neg2 b208) b7
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b297 : ¬ v 297 := u3x0 h.g16.c1458 (neg2 b94) b28
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b80 : ¬ v 80 := u12x0 (d13877 v h) b28 b476 b298 b346 b297 b475 b345 b294 b342 b8 (neg2 b85)
  have b62 : ¬ v 62 := u9x0 (d14677 v h) b297 b345 b298 b346 b476 b8 b475 (neg2 b85)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b544 : v 544 := u8x0 (d13505 v h) b8 (neg2 b378) b476 b475 b4 (neg2 b85) b60
  have b58 : ¬ v 58 := u7x0 (d13827 v h) (neg2 b378) b476 b475 b7 b1 (neg2 b84)
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b508 : v 508 := u14x0 (d13831 v h) b36 (neg2 b64) b476 (neg2 b378) b123 b475 b7 b124 b33 b8 b1 (neg2 b2) (neg2 b69)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b9 : v 9 := u8x0 (d13926 v h) (neg2 b63) b1 (neg2 b378) b7 b475 b476 (neg2 b84)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  exact u11x11 (d14699 v h) (neg2 b508) b80 (neg2 b9) (neg2 b57) b21 (neg2 b544) (neg2 b18) b257 (neg2 b20) (neg2 b17) (neg2 b69)

theorem d14877 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ ¬ v 20 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b25 : v 25 := u3x0 (d14794 v h) (neg2 b17) (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b33 : v 33 := u4x0 (d14876 v h) (neg2 b20) (neg2 b17) (neg2 b69)
  have b36 : ¬ v 36 := u4x3 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b33)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b19 : ¬ v 19 := u4x1 h.g3.c310 (neg2 b17) (neg2 b25) (neg2 b27)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b75 : v 75 := u4x0 (d9132 v h) (neg2 b3) (neg2 b33) (neg2 b17)
  have b35 : ¬ v 35 := u4x3 h.g5.c422 (neg2 b25) (neg2 b27) (neg2 b33)
  have b336 : ¬ v 336 := u3x0 h.g20.c1764 (neg2 b75) b35
  have b288 : ¬ v 288 := u3x0 h.g16.c1392 (neg2 b75) b35
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b79 : ¬ v 79 := u9x4 (d10522 v h) b6 b288 (neg2 b93) b19 b336 b340 b292 (neg2 b85)
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b28 : ¬ v 28 := u4x3 h.g3.c311 (neg2 b17) (neg2 b20) (neg2 b25)
  have b297 : ¬ v 297 := u3x0 h.g16.c1458 (neg2 b94) b28
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b294 : ¬ v 294 := u3x0 h.g16.c1437 (neg2 b75) b36
  have b342 : ¬ v 342 := u3x0 h.g20.c1809 (neg2 b75) b36
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b476 : ¬ v 476 := u3x0 (d14842 v h) (neg2 b17) (neg2 b69)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b80 : ¬ v 80 := u12x0 (d13877 v h) b28 b476 b298 b346 b297 b475 b345 b294 b342 b8 (neg2 b85)
  have b78 : ¬ v 78 := u11x0 (d14515 v h) b297 b345 b298 b346 b476 b342 b294 b8 b475 (neg2 b85)
  have b62 : ¬ v 62 := u9x0 (d14677 v h) b297 b345 b298 b346 b476 b8 b475 (neg2 b85)
  have b14 : ¬ v 14 := u9x1 (d13052 v h) (neg2 b33) b79 (neg2 b25) (neg2 b27) (neg2 b3) b192 b194 (neg2 b75)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b507 : ¬ v 507 := u3x0 h.g29.c2547 (neg2 b378) b36
  have b219 : v 219 := u6x3 (d9860 v h) b80 (neg2 b72) b218 b8 b217
  have b29 : ¬ v 29 := u7x0 (d14864 v h) b36 b18 b507 (neg2 b20) (neg2 b17) (neg2 b69)
  have b101 : v 101 := u2x1 h.g12.c1081 (neg2 b219)
  exact u4x4 (d14810 v h) b29 (neg2 b101) (neg2 b94) b242

theorem d14878 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b476 : ¬ v 476 := u3x0 (d14842 v h) (neg2 b17) (neg2 b69)
  have b25 : v 25 := u3x0 (d14794 v h) (neg2 b17) (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b28 : ¬ v 28 := u4x3 h.g3.c311 (neg2 b17) (neg2 b20) (neg2 b25)
  have b33 : v 33 := u4x0 (d14876 v h) (neg2 b20) (neg2 b17) (neg2 b69)
  have b75 : v 75 := u4x0 (d9132 v h) (neg2 b3) (neg2 b33) (neg2 b17)
  have b36 : ¬ v 36 := u4x3 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b33)
  have b342 : ¬ v 342 := u3x0 h.g20.c1809 (neg2 b75) b36
  have b294 : ¬ v 294 := u3x0 h.g16.c1437 (neg2 b75) b36
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b297 : ¬ v 297 := u3x0 h.g16.c1458 (neg2 b94) b28
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b18 : v 18 := u4x0 (d14877 v h) (neg2 b20) (neg2 b17) (neg2 b69)
  have b507 : ¬ v 507 := u4x0 (d11452 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b475 : ¬ v 475 := u4x0 (d13466 v h) (neg2 b17) (neg2 b18) (neg2 b376)
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b80 : ¬ v 80 := u12x0 (d13877 v h) b28 b476 b298 b346 b297 b475 b345 b294 b342 b8 (neg2 b85)
  have b62 : ¬ v 62 := u9x0 (d14677 v h) b297 b345 b298 b346 b476 b8 b475 (neg2 b85)
  have b88 : ¬ v 88 := u3x1 h.g8.c764 (neg2 b137) b34
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b508 : v 508 := u9x2 (d13517 v h) b36 b34 (neg2 b378) b8 b476 b475 b507 b60
  have b544 : v 544 := u8x0 (d13505 v h) b8 (neg2 b378) b476 b475 b4 (neg2 b85) b60
  have b58 : ¬ v 58 := u7x0 (d13827 v h) (neg2 b378) b476 b475 b7 b1 (neg2 b84)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b9 : v 9 := u8x0 (d13926 v h) (neg2 b63) b1 (neg2 b378) b7 b475 b476 (neg2 b84)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  exact u11x11 (d14699 v h) (neg2 b508) b80 (neg2 b9) (neg2 b57) b21 (neg2 b544) (neg2 b18) b257 (neg2 b20) (neg2 b17) (neg2 b69)

theorem d14879 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 38 ∨ v 34 ∨ ¬ v 544 ∨ ¬ v 377 ∨ ¬ v 27 ∨ v 444 ∨ ¬ v 22 ∨ ¬ v 379 ∨ v 411 ∨ v 443 ∨ v 10 ∨ ¬ v 102 ∨ v 508 ∨ ¬ v 29 ∨ v 507 ∨ ¬ v 3 ∨ ¬ v 17 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b544 : v 544 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b40 : ¬ v 40 := u4x3 h.g4.c363 (neg2 b22) (neg2 b24) (neg2 b38)
  have b66 : ¬ v 66 := u3x1 h.g31.c2726 (neg2 b544) b16
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b35 : v 35 := u8x1 (d4989 v h) (neg2 b102) b40 b612 b508 b443 (neg2 b377) b444
  have b37 : v 37 := u10x5 (d14012 v h) (neg2 b102) (neg2 b379) b508 b612 b34 b10 b411 b507 b60
  exact u4x4 h.g5.c435 (neg2 b27) (neg2 b29) (neg2 b35) (neg2 b37)

theorem d14880 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 33 ∨ v 18 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b20 : ¬ v 20 := u3x0 (d14878 v h) (neg2 b17) (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b25 : v 25 := u3x0 (d14794 v h) (neg2 b17) (neg2 b69)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b25) (neg2 b29)
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b21 : ¬ v 21 := u4x1 h.g3.c312 (neg2 b17) (neg2 b25) (neg2 b29)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b476 : ¬ v 476 := u3x0 (d14842 v h) (neg2 b17) (neg2 b69)
  have b508 : ¬ v 508 := u6x2 (d10511 v h) b476 b475 b208 b207 b206
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b194 : ¬ v 194 := u2x0 h.g11.c971 b100
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b62 : ¬ v 62 := u9x0 (d14677 v h) b297 b345 b298 b346 b476 b8 b475 (neg2 b85)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b576 : v 576 := u7x1 (d14731 v h) b8 b476 (neg2 b378) b18 b20 (neg2 b69)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b79 : ¬ v 79 := u2x1 h.g35.c3057 (neg2 b576)
  have b63 : ¬ v 63 := u3x1 h.g35.c3062 (neg2 b576) b21
  have b72 : v 72 := u2x0 h.g8.c734 (neg2 b65)
  have b73 : v 73 := u2x0 h.g10.c872 (neg2 b65)
  have b74 : v 74 := u2x0 h.g11.c1010 (neg2 b65)
  have b75 : v 75 := u2x0 h.g13.c1148 (neg2 b65)
  have b282 : ¬ v 282 := u2x0 h.g15.c1341 (neg2 b65)
  have b294 : ¬ v 294 := u2x0 h.g16.c1431 (neg2 b65)
  have b330 : ¬ v 330 := u2x0 h.g19.c1713 (neg2 b65)
  have b342 : ¬ v 342 := u2x0 h.g20.c1803 (neg2 b65)
  have b183 : v 183 := u6x3 (d9836 v h) b79 (neg2 b72) b184 b182 b6
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b78 : ¬ v 78 := u11x0 (d14515 v h) b297 b345 b298 b346 b476 b342 b294 b8 b475 (neg2 b85)
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  have b23 : ¬ v 23 := u4x3 h.g2.c174 (neg2 b3) (neg2 b14) (neg2 b17)
  have b31 : ¬ v 31 := u4x3 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b25)
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b444 : ¬ v 444 := u3x0 h.g26.c2306 (neg2 b65) b23
  have b188 : ¬ v 188 := u2x0 h.g11.c956 b31
  have b12 : ¬ v 12 := u4x1 h.g2.c173 (neg2 b3) (neg2 b17) (neg2 b22)
  have b30 : ¬ v 30 := u4x3 h.g3.c313 (neg2 b17) (neg2 b22) (neg2 b25)
  have b27 : v 27 := u6x5 (d9841 v h) b79 (neg2 b74) b189 b188 b187
  have b152 : ¬ v 152 := u2x0 h.g9.c815 b30
  have b19 : ¬ v 19 := u4x1 h.g3.c310 (neg2 b17) (neg2 b25) (neg2 b27)
  have b26 : v 26 := u6x5 (d9817 v h) b78 (neg2 b74) b154 b153 b152
  have b61 : ¬ v 61 := u9x1 (d6513 v h) b19 b444 b443 b575 b20 b475 (neg2 b93) b476
  have b1 : ¬ v 1 := u4x0 h.g0.c57 (neg2 b2) (neg2 b25) (neg2 b26)
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b25) (neg2 b26)
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b544 : v 544 := u8x4 (d12669 v h) b62 b475 b6 b8 b4 (neg2 b85) b20
  have b58 : ¬ v 58 := u6x0 (d14030 v h) b9 b1 b508 b33 (neg2 b84)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b7 : ¬ v 7 := u16x8 (d14019 v h) b20 (neg2 b29) b189 (neg2 b102) b508 (neg2 b36) b10 b411 b19 b18 b8 b476 b507 b5 (neg2 b69)
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b13 : v 13 := u7x0 (d13608 v h) (neg2 b65) b7 b62 b1 b475 (neg2 b84)
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b34 : ¬ v 34 := u9x0 (d12501 v h) (neg2 b13) b79 (neg2 b26) (neg2 b27) b192 (neg2 b2) b194 (neg2 b75)
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b24 : ¬ v 24 := u19x0 (d14879 v h) (neg2 b38) b34 (neg2 b544) (neg2 b377) (neg2 b27) b444 (neg2 b22) (neg2 b379) b411 b443 b10 (neg2 b102) b508 (neg2 b29) b507 (neg2 b3) (neg2 b17) b60
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b81 : v 81 := u6x0 (d9888 v h) (neg2 b73) b259 b21 b257 b258
  have b380 : v 380 := u2x0 h.g30.c2658 (neg2 b81)
  have b331 : ¬ v 331 := u3x0 h.g19.c1727 (neg2 b81) b34
  have b283 : ¬ v 283 := u3x0 h.g15.c1355 (neg2 b81) b34
  have b329 : ¬ v 329 := u7x4 (d10071 v h) b4 (neg2 b85) b334 b331 b333 b330
  have b281 : ¬ v 281 := u7x2 (d10015 v h) b4 (neg2 b85) b286 b283 b282 b285
  have b434 : ¬ v 434 := u2x0 h.g25.c2249 b329
  have b433 : ¬ v 433 := u2x0 h.g25.c2246 b281
  exact u5x5 (d9916 v h) b60 (neg2 b380) b12 b434 b433

theorem d14881 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ v 351 ∨ v 303 ∨ v 304 ∨ v 10 ∨ v 508 ∨ v 352 ∨ v 507 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inl z))
  have b303 : ¬ v 303 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b304 : ¬ v 304 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b352 : ¬ v 352 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b349 : ¬ v 349 := u2x0 h.g21.c1857 (neg2 b63)
  have b348 : ¬ v 348 := u2x0 h.g21.c1846 (neg2 b63)
  have b300 : ¬ v 300 := u2x0 h.g17.c1474 (neg2 b63)
  have b301 : ¬ v 301 := u2x0 h.g17.c1485 (neg2 b63)
  have b347 : ¬ v 347 := u7x3 (d10095 v h) b10 (neg2 b85) b352 b349 b351 b348
  have b299 : ¬ v 299 := u7x2 (d10037 v h) b10 (neg2 b85) b301 b300 b303 b304
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  exact u2x2 h.g29.c2560 (neg2 b509) b299

theorem d14882 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ v 33 ∨ v 18 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b8 : v 8 := u5x0 (d14880 v h) b33 b18 (neg2 b17) (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : ¬ v 20 := u3x0 (d14878 v h) (neg2 b17) (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b352 : ¬ v 352 := u3x0 (d13653 v h) b208 (neg2 b69)
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b476 : ¬ v 476 := u3x0 (d14842 v h) (neg2 b17) (neg2 b69)
  have b508 : ¬ v 508 := u6x2 (d10511 v h) b476 b475 b208 b207 b206
  have b25 : v 25 := u3x0 (d14794 v h) (neg2 b17) (neg2 b69)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b25) (neg2 b29)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b304 : ¬ v 304 := u7x0 (d12715 v h) b207 (neg2 b36) b208 (neg2 b102) b242 (neg2 b69)
  have b21 : ¬ v 21 := u4x1 h.g3.c312 (neg2 b17) (neg2 b25) (neg2 b29)
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b63 : ¬ v 63 := u9x0 (d14881 v h) b351 b303 b304 b10 b508 b352 b507 (neg2 b85)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b72 : v 72 := u2x0 h.g8.c730 (neg2 b61)
  have b183 : v 183 := u6x3 (d9836 v h) b79 (neg2 b72) b184 b182 b6
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b23 : ¬ v 23 := u4x3 h.g2.c174 (neg2 b3) (neg2 b14) (neg2 b17)
  have b39 : ¬ v 39 := u4x3 h.g3.c245 (neg2 b8) (neg2 b14) (neg2 b36)
  have b65 : ¬ v 65 := u3x1 h.g26.c2306 (neg2 b444) b23
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  have b576 : ¬ v 576 := u2x0 h.g35.c3056 b65
  have b347 : ¬ v 347 := u7x0 (d14522 v h) b18 b10 b576 (neg2 b379) b21 (neg2 b69)
  have b514 : ¬ v 514 := u2x0 h.g29.c2583 b347
  have b534 : ¬ v 534 := u2x0 h.g30.c2638 b347
  have b513 : v 513 := u4x1 (d9770 v h) b63 b514 b33
  have b533 : v 533 := u5x4 (d9992 v h) b63 (neg2 b381) b39 b534
  have b41 : v 41 := u2x1 h.g29.c2582 (neg2 b513)
  have b47 : v 47 := u2x1 h.g30.c2637 (neg2 b533)
  exact u4x4 h.g3.c258 (neg2 b3) (neg2 b14) (neg2 b41) (neg2 b47)

theorem d14883 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ ¬ v 544 ∨ v 33 ∨ v 18 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b544 : v 544 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b25 : v 25 := u3x0 (d14794 v h) (neg2 b17) (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : ¬ v 20 := u3x0 (d14878 v h) (neg2 b17) (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b25) (neg2 b29)
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b73 : v 73 := u2x0 h.g10.c871 (neg2 b64)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b78 : ¬ v 78 := u2x1 h.g31.c2719 (neg2 b544)
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b30 : ¬ v 30 := u4x3 h.g3.c313 (neg2 b17) (neg2 b22) (neg2 b25)
  have b608 : ¬ v 608 := u3x0 h.g38.c3401 (neg2 b64) b30
  have b61 : ¬ v 61 := u3x1 h.g31.c2722 (neg2 b544) b6
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b444 : ¬ v 444 := u5x0 (d14882 v h) b33 b18 (neg2 b17) (neg2 b69)
  have b8 : v 8 := u5x0 (d14880 v h) b33 b18 (neg2 b17) (neg2 b69)
  have b28 : ¬ v 28 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b25)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b352 : ¬ v 352 := u3x0 (d13653 v h) b208 (neg2 b69)
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b476 : ¬ v 476 := u3x0 (d14842 v h) (neg2 b17) (neg2 b69)
  have b508 : ¬ v 508 := u6x2 (d10511 v h) b476 b475 b208 b207 b206
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b304 : ¬ v 304 := u7x0 (d12715 v h) b207 (neg2 b36) b208 (neg2 b102) b242 (neg2 b69)
  have b21 : ¬ v 21 := u4x1 h.g3.c312 (neg2 b17) (neg2 b25) (neg2 b29)
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b63 : ¬ v 63 := u9x0 (d14881 v h) b351 b303 b304 b10 b508 b352 b507 (neg2 b85)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b19 : v 19 := u8x5 (d9531 v h) b20 (neg2 b93) b575 b476 b475 (neg2 b62) b443
  have b347 : ¬ v 347 := u7x0 (d14522 v h) b18 b10 b576 (neg2 b379) b21 (neg2 b69)
  have b27 : ¬ v 27 := u4x3 h.g3.c310 (neg2 b17) (neg2 b19) (neg2 b25)
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b607 : ¬ v 607 := u3x0 h.g38.c3389 (neg2 b377) b27
  have b335 : ¬ v 335 := u8x0 (d12010 v h) b27 b476 b608 b475 b607 b28 (neg2 b101)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b445 : v 445 := u4x1 (d10342 v h) b335 b443 b444
  exact u3x3 h.g26.c2312 (neg2 b445) (neg2 b299) b21

theorem d14884 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ v 4 ∨ v 33 ∨ v 18 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b25 : v 25 := u3x0 (d14794 v h) (neg2 b17) (neg2 b69)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : ¬ v 20 := u3x0 (d14878 v h) (neg2 b17) (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b25) (neg2 b29)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b352 : ¬ v 352 := u3x0 (d13653 v h) b208 (neg2 b69)
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b476 : ¬ v 476 := u3x0 (d14842 v h) (neg2 b17) (neg2 b69)
  have b508 : ¬ v 508 := u6x2 (d10511 v h) b476 b475 b208 b207 b206
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b304 : ¬ v 304 := u7x0 (d12715 v h) b207 (neg2 b36) b208 (neg2 b102) b242 (neg2 b69)
  have b21 : ¬ v 21 := u4x1 h.g3.c312 (neg2 b17) (neg2 b25) (neg2 b29)
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b63 : ¬ v 63 := u9x0 (d14881 v h) b351 b303 b304 b10 b508 b352 b507 (neg2 b85)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b444 : ¬ v 444 := u5x0 (d14882 v h) b33 b18 (neg2 b17) (neg2 b69)
  have b544 : v 544 := u8x3 (d14573 v h) b4 b411 b18 b444 (neg2 b85) b6 b60
  have b62 : ¬ v 62 := u6x0 (d14883 v h) (neg2 b544) b33 b18 (neg2 b17) (neg2 b69)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b74 : v 74 := u4x0 (d9478 v h) b6 (neg2 b85) b4
  have b78 : ¬ v 78 := u2x1 h.g31.c2719 (neg2 b544)
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b73 : v 73 := u2x0 h.g10.c871 (neg2 b64)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b30 : ¬ v 30 := u4x3 h.g3.c313 (neg2 b17) (neg2 b22) (neg2 b25)
  have b152 : ¬ v 152 := u2x0 h.g9.c815 b30
  have b26 : v 26 := u6x5 (d9817 v h) b78 (neg2 b74) b154 b153 b152
  have b1 : ¬ v 1 := u4x0 h.g0.c57 (neg2 b2) (neg2 b25) (neg2 b26)
  have b75 : v 75 := u2x0 h.g13.c1147 (neg2 b64)
  have b72 : v 72 := u2x0 h.g8.c733 (neg2 b64)
  have b57 : v 57 := u2x0 h.g7.c595 (neg2 b64)
  have b8 : v 8 := u5x0 (d14880 v h) b33 b18 (neg2 b17) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b194 : ¬ v 194 := u2x0 h.g11.c971 b100
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b19 : ¬ v 19 := u4x1 h.g3.c310 (neg2 b17) (neg2 b25) (neg2 b27)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b576 : v 576 := u9x3 (d5984 v h) b20 b475 (neg2 b93) b444 b476 b443 b575 b19
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b79 : ¬ v 79 := u2x1 h.g35.c3057 (neg2 b576)
  have b14 : v 14 := u3x2 h.g31.c2725 (neg2 b544) (neg2 b65)
  have b7 : ¬ v 7 := u10x4 (d14777 v h) b79 (neg2 b57) (neg2 b72) b5 (neg2 b8) b100 b182 b6 b177
  have b39 : ¬ v 39 := u4x3 h.g3.c245 (neg2 b8) (neg2 b14) (neg2 b36)
  have b13 : v 13 := u7x0 (d13608 v h) (neg2 b65) b7 b62 b1 b475 (neg2 b84)
  have b193 : ¬ v 193 := u2x0 h.g11.c970 b39
  have b612 : ¬ v 612 := u3x0 h.g39.c3443 (neg2 b65) b39
  have b34 : ¬ v 34 := u9x0 (d12501 v h) (neg2 b13) b79 (neg2 b26) (neg2 b27) b192 (neg2 b2) b194 (neg2 b75)
  have b35 : v 35 := u6x4 (d9844 v h) b79 (neg2 b75) b193 b194 b192
  have b37 : v 37 := u10x5 (d14012 v h) (neg2 b102) (neg2 b379) b508 b612 b34 b10 b411 b507 b60
  exact u4x4 h.g5.c435 (neg2 b27) (neg2 b29) (neg2 b35) (neg2 b37)

theorem d14885 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 33 ∨ v 18 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b444 : ¬ v 444 := u5x0 (d14882 v h) b33 b18 (neg2 b17) (neg2 b69)
  have b8 : v 8 := u5x0 (d14880 v h) b33 b18 (neg2 b17) (neg2 b69)
  have b25 : v 25 := u3x0 (d14794 v h) (neg2 b17) (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : ¬ v 20 := u3x0 (d14878 v h) (neg2 b17) (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b25) (neg2 b29)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b352 : ¬ v 352 := u3x0 (d13653 v h) b208 (neg2 b69)
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b476 : ¬ v 476 := u3x0 (d14842 v h) (neg2 b17) (neg2 b69)
  have b508 : ¬ v 508 := u6x2 (d10511 v h) b476 b475 b208 b207 b206
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b304 : ¬ v 304 := u7x0 (d12715 v h) b207 (neg2 b36) b208 (neg2 b102) b242 (neg2 b69)
  have b21 : ¬ v 21 := u4x1 h.g3.c312 (neg2 b17) (neg2 b25) (neg2 b29)
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b63 : ¬ v 63 := u9x0 (d14881 v h) b351 b303 b304 b10 b508 b352 b507 (neg2 b85)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b74 : v 74 := u4x0 (d9478 v h) b6 (neg2 b85) b4
  have b544 : v 544 := u8x3 (d14573 v h) b4 b411 b18 b444 (neg2 b85) b6 b60
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b57 : v 57 := u2x0 h.g7.c595 (neg2 b64)
  have b72 : v 72 := u2x0 h.g8.c733 (neg2 b64)
  have b300 : ¬ v 300 := u2x0 h.g17.c1475 (neg2 b64)
  have b27 : ¬ v 27 := u6x0 (d14884 v h) b4 b33 b18 (neg2 b17) (neg2 b69)
  have b79 : v 79 := u17x0 (d14751 v h) (neg2 b72) (neg2 b57) (neg2 b74) b411 (neg2 b8) b27 b444 b476 b18 (neg2 b29) b189 b184 b179 b475 b6 (neg2 b69)
  have b576 : ¬ v 576 := u2x0 h.g35.c3057 (neg2 b79)
  have b301 : ¬ v 301 := u3x0 h.g17.c1488 (neg2 b79) b21
  have b347 : ¬ v 347 := u7x0 (d14522 v h) b18 b10 b576 (neg2 b379) b21 (neg2 b69)
  have b299 : ¬ v 299 := u7x2 (d10037 v h) b10 (neg2 b85) b301 b300 b303 b304
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  exact u2x2 h.g29.c2560 (neg2 b509) b299

theorem d14886 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 18 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b25 : v 25 := u3x0 (d14794 v h) (neg2 b17) (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : ¬ v 20 := u3x0 (d14878 v h) (neg2 b17) (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b25) (neg2 b29)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b352 : ¬ v 352 := u3x0 (d13653 v h) b208 (neg2 b69)
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b476 : ¬ v 476 := u3x0 (d14842 v h) (neg2 b17) (neg2 b69)
  have b508 : ¬ v 508 := u6x2 (d10511 v h) b476 b475 b208 b207 b206
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b304 : ¬ v 304 := u7x0 (d12715 v h) b207 (neg2 b36) b208 (neg2 b102) b242 (neg2 b69)
  have b21 : ¬ v 21 := u4x1 h.g3.c312 (neg2 b17) (neg2 b25) (neg2 b29)
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b63 : ¬ v 63 := u9x0 (d14881 v h) b351 b303 b304 b10 b508 b352 b507 (neg2 b85)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b8 : v 8 := u5x0 (d14880 v h) b33 b18 (neg2 b17) (neg2 b69)
  have b444 : ¬ v 444 := u5x0 (d14882 v h) b33 b18 (neg2 b17) (neg2 b69)
  have b4 : v 4 := u5x0 (d14885 v h) b33 b18 (neg2 b17) (neg2 b69)
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b7 : ¬ v 7 := u4x1 h.g0.c9 (neg2 b2) (neg2 b4) (neg2 b8)
  have b27 : v 27 := u12x3 (d14750 v h) (neg2 b4) b411 (neg2 b8) b444 b476 b18 b33 b20 b475 b138 (neg2 b69)
  have b62 : ¬ v 62 := u9x0 (d14769 v h) b7 b476 b346 b298 b297 b345 b475 (neg2 b84)
  have b19 : ¬ v 19 := u4x1 h.g3.c310 (neg2 b17) (neg2 b25) (neg2 b27)
  have b576 : v 576 := u9x3 (d5984 v h) b20 b475 (neg2 b93) b444 b476 b443 b575 b19
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b72 : ¬ v 72 := u12x3 (d14681 v h) (neg2 b576) b1 (neg2 b4) b7 b62 b184 b475 b182 (neg2 b2) b6 (neg2 b84)
  exact u2x2 h.g8.c734 b72 (neg2 b65)

theorem d14887 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b25 : v 25 := u3x0 (d14794 v h) (neg2 b17) (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : ¬ v 20 := u3x0 (d14878 v h) (neg2 b17) (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b25) (neg2 b29)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b352 : ¬ v 352 := u3x0 (d13653 v h) b208 (neg2 b69)
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b476 : ¬ v 476 := u3x0 (d14842 v h) (neg2 b17) (neg2 b69)
  have b508 : ¬ v 508 := u6x2 (d10511 v h) b476 b475 b208 b207 b206
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b304 : ¬ v 304 := u7x0 (d12715 v h) b207 (neg2 b36) b208 (neg2 b102) b242 (neg2 b69)
  have b21 : ¬ v 21 := u4x1 h.g3.c312 (neg2 b17) (neg2 b25) (neg2 b29)
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b63 : ¬ v 63 := u9x0 (d14881 v h) b351 b303 b304 b10 b508 b352 b507 (neg2 b85)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b194 : ¬ v 194 := u2x0 h.g11.c971 b100
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b33 : v 33 := u4x0 (d14886 v h) b18 (neg2 b17) (neg2 b69)
  have b75 : v 75 := u4x0 (d9132 v h) (neg2 b3) (neg2 b33) (neg2 b17)
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b576 : v 576 := u7x0 (d13720 v h) b411 b8 b476 b18 b20 (neg2 b69)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b79 : ¬ v 79 := u2x1 h.g35.c3057 (neg2 b576)
  have b72 : v 72 := u2x0 h.g8.c734 (neg2 b65)
  have b74 : v 74 := u2x0 h.g11.c1010 (neg2 b65)
  have b183 : v 183 := u6x3 (d9836 v h) b79 (neg2 b72) b184 b182 b6
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b31 : ¬ v 31 := u4x3 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b25)
  have b27 : ¬ v 27 := u9x4 (d13052 v h) (neg2 b33) (neg2 b14) b79 (neg2 b25) (neg2 b3) b192 b194 (neg2 b75)
  have b188 : ¬ v 188 := u2x0 h.g11.c956 b31
  exact u6x6 (d9841 v h) b79 (neg2 b74) b189 b188 b187 b27

theorem d14888 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 33 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : ¬ v 20 := u3x0 (d14878 v h) (neg2 b17) (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b18 : v 18 := u3x0 (d14887 v h) (neg2 b17) (neg2 b69)
  have b89 : ¬ v 89 := u5x0 (d11592 v h) (neg2 b137) (neg2 b69) (neg2 b18) (neg2 b17)
  have b476 : ¬ v 476 := u3x0 (d14842 v h) (neg2 b17) (neg2 b69)
  have b90 : ¬ v 90 := u5x0 (d11611 v h) (neg2 b69) (neg2 b137) (neg2 b17) (neg2 b18)
  have b62 : ¬ v 62 := u9x0 (d14775 v h) b476 b90 b89 b346 b298 b297 b345 b475
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b74 : v 74 := u4x0 (d9478 v h) b6 (neg2 b85) b4
  have b25 : v 25 := u3x0 (d14794 v h) (neg2 b17) (neg2 b69)
  have b26 : ¬ v 26 := u4x3 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b25)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b87 : ¬ v 87 := u5x0 (d6976 v h) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b18)
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b21 : ¬ v 21 := u4x1 h.g3.c312 (neg2 b17) (neg2 b25) (neg2 b29)
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b352 : ¬ v 352 := u3x0 (d13653 v h) b208 (neg2 b69)
  have b508 : ¬ v 508 := u6x2 (d10511 v h) b476 b475 b208 b207 b206
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b25) (neg2 b29)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b304 : ¬ v 304 := u7x0 (d12715 v h) b207 (neg2 b36) b208 (neg2 b102) b242 (neg2 b69)
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b63 : ¬ v 63 := u9x0 (d14881 v h) b351 b303 b304 b10 b508 b352 b507 (neg2 b85)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b443 : ¬ v 443 := u3x0 h.g26.c2295 (neg2 b379) b21
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b544 : v 544 := u8x4 (d12669 v h) b62 b475 b6 b8 b4 (neg2 b85) b20
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b78 : ¬ v 78 := u2x1 h.g31.c2719 (neg2 b544)
  have b61 : ¬ v 61 := u3x1 h.g31.c2722 (neg2 b544) b6
  have b72 : v 72 := u2x0 h.g8.c733 (neg2 b64)
  have b73 : v 73 := u2x0 h.g10.c871 (neg2 b64)
  have b75 : v 75 := u2x0 h.g13.c1147 (neg2 b64)
  have b294 : ¬ v 294 := u2x0 h.g16.c1430 (neg2 b64)
  have b342 : ¬ v 342 := u2x0 h.g20.c1802 (neg2 b64)
  have b152 : v 152 := u6x4 (d9817 v h) b78 (neg2 b74) b154 b153 b26
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b30 : v 30 := u2x1 h.g9.c815 (neg2 b152)
  have b34 : v 34 := u9x3 (d13744 v h) b63 b21 b33 b443 b444 (neg2 b18) (neg2 b17) (neg2 b376)
  have b22 : ¬ v 22 := u4x1 h.g3.c313 (neg2 b17) (neg2 b25) (neg2 b30)
  have b7 : ¬ v 7 := u4x1 h.g1.c93 (neg2 b2) (neg2 b34) (neg2 b36)
  have b576 : ¬ v 576 := u3x0 h.g35.c3063 (neg2 b64) b22
  have b58 : ¬ v 58 := u7x0 (d13827 v h) (neg2 b378) b476 b475 b7 b1 (neg2 b84)
  have b19 : v 19 := u8x6 (d6887 v h) (neg2 b378) (neg2 b93) b475 b444 b576 b476 b20
  have b5 : ¬ v 5 := u4x1 h.g0.c36 (neg2 b2) (neg2 b18) (neg2 b19)
  have b27 : ¬ v 27 := u4x3 h.g3.c310 (neg2 b17) (neg2 b19) (neg2 b25)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b80 : v 80 := u9x3 (d13633 v h) b87 b94 b8 (neg2 b73) (neg2 b72) (neg2 b3) b20 (neg2 b17)
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b28 : v 28 := u12x1 (d13877 v h) (neg2 b80) b476 b298 b346 b297 b475 b345 b294 b342 b8 (neg2 b85)
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  exact u4x4 h.g5.c440 (neg2 b28) (neg2 b30) (neg2 b36) (neg2 b38)

theorem d14889 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ ¬ v 8 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : ¬ v 20 := u3x0 (d14878 v h) (neg2 b17) (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b18 : v 18 := u3x0 (d14887 v h) (neg2 b17) (neg2 b69)
  have b89 : ¬ v 89 := u5x0 (d11592 v h) (neg2 b137) (neg2 b69) (neg2 b18) (neg2 b17)
  have b476 : ¬ v 476 := u3x0 (d14842 v h) (neg2 b17) (neg2 b69)
  have b90 : ¬ v 90 := u5x0 (d11611 v h) (neg2 b69) (neg2 b137) (neg2 b17) (neg2 b18)
  have b62 : ¬ v 62 := u9x0 (d14775 v h) b476 b90 b89 b346 b298 b297 b345 b475
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b25 : v 25 := u3x0 (d14794 v h) (neg2 b17) (neg2 b69)
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b21 : ¬ v 21 := u4x1 h.g3.c312 (neg2 b17) (neg2 b25) (neg2 b29)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b25) (neg2 b29)
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b19 : v 19 := u8x5 (d6313 v h) b21 b136 b507 (neg2 b444) b6 (neg2 b18) b10
  have b57 : v 57 := u2x0 h.g7.c592 (neg2 b61)
  have b72 : v 72 := u2x0 h.g8.c730 (neg2 b61)
  have b5 : ¬ v 5 := u4x1 h.g0.c36 (neg2 b2) (neg2 b18) (neg2 b19)
  have b373 : ¬ v 373 := u3x0 h.g23.c2050 (neg2 b61) b5
  have b540 : ¬ v 540 := u3x0 h.g31.c2681 (neg2 b61) b5
  have b7 : ¬ v 7 := u10x4 (d14777 v h) b79 (neg2 b57) (neg2 b72) b5 (neg2 b8) b100 b182 b6 b177
  exact u8x8 (d12363 v h) b1 b475 b7 b540 b373 b476 (neg2 b378) (neg2 b84)

theorem d14890 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : ¬ v 20 := u3x0 (d14878 v h) (neg2 b17) (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b18 : v 18 := u3x0 (d14887 v h) (neg2 b17) (neg2 b69)
  have b89 : ¬ v 89 := u5x0 (d11592 v h) (neg2 b137) (neg2 b69) (neg2 b18) (neg2 b17)
  have b476 : ¬ v 476 := u3x0 (d14842 v h) (neg2 b17) (neg2 b69)
  have b90 : ¬ v 90 := u5x0 (d11611 v h) (neg2 b69) (neg2 b137) (neg2 b17) (neg2 b18)
  have b62 : ¬ v 62 := u9x0 (d14775 v h) b476 b90 b89 b346 b298 b297 b345 b475
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b25 : v 25 := u3x0 (d14794 v h) (neg2 b17) (neg2 b69)
  have b26 : ¬ v 26 := u4x3 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b25)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b74 : v 74 := u4x0 (d9478 v h) b6 (neg2 b85) b4
  have b330 : ¬ v 330 := u3x0 h.g19.c1718 (neg2 b74) b26
  have b282 : ¬ v 282 := u3x0 h.g15.c1346 (neg2 b74) b26
  have b87 : ¬ v 87 := u5x0 (d6976 v h) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b18)
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b21 : ¬ v 21 := u4x1 h.g3.c312 (neg2 b17) (neg2 b25) (neg2 b29)
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b352 : ¬ v 352 := u3x0 (d13653 v h) b208 (neg2 b69)
  have b508 : ¬ v 508 := u6x2 (d10511 v h) b476 b475 b208 b207 b206
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b25) (neg2 b29)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b304 : ¬ v 304 := u7x0 (d12715 v h) b207 (neg2 b36) b208 (neg2 b102) b242 (neg2 b69)
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b63 : ¬ v 63 := u9x0 (d14881 v h) b351 b303 b304 b10 b508 b352 b507 (neg2 b85)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b547 : ¬ v 547 := u3x0 h.g32.c2756 (neg2 b379) b21
  have b575 : ¬ v 575 := u3x0 h.g35.c3053 (neg2 b379) b21
  have b443 : ¬ v 443 := u3x0 h.g26.c2295 (neg2 b379) b21
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b194 : ¬ v 194 := u2x0 h.g11.c971 b100
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b8 : v 8 := u4x0 (d14888 v h) b33 (neg2 b17) (neg2 b69)
  have b28 : ¬ v 28 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b25)
  have b294 : ¬ v 294 := u3x0 h.g16.c1436 (neg2 b74) b28
  have b342 : ¬ v 342 := u3x0 h.g20.c1808 (neg2 b74) b28
  have b444 : ¬ v 444 := u4x0 (d14889 v h) (neg2 b8) (neg2 b17) (neg2 b69)
  have b34 : v 34 := u9x3 (d13744 v h) b63 b21 b33 b443 b444 (neg2 b18) (neg2 b17) (neg2 b376)
  have b7 : ¬ v 7 := u4x1 h.g1.c93 (neg2 b2) (neg2 b34) (neg2 b36)
  have b58 : ¬ v 58 := u7x0 (d13827 v h) (neg2 b378) b476 b475 b7 b1 (neg2 b84)
  have b75 : v 75 := u7x0 (d14617 v h) b7 b1 (neg2 b378) b476 b475 (neg2 b84)
  have b80 : ¬ v 80 := u12x3 (d13836 v h) b28 b297 b345 b342 b294 b476 b475 b346 b298 b7 (neg2 b84)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b79 : ¬ v 79 := u11x0 (d14064 v h) (neg2 b57) b7 b297 b345 b20 b346 b298 b475 b476 (neg2 b84)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b94 : v 94 := u10x0 (d13556 v h) b7 b20 (neg2 b73) (neg2 b57) b80 (neg2 b18) b222 (neg2 b2) b212
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b333 : ¬ v 333 := u3x0 h.g19.c1740 (neg2 b94) b26
  have b285 : ¬ v 285 := u3x0 h.g15.c1368 (neg2 b94) b26
  have b19 : ¬ v 19 := u4x1 h.g3.c310 (neg2 b17) (neg2 b25) (neg2 b27)
  have b78 : ¬ v 78 := u9x1 (d14246 v h) (neg2 b101) b26 b4 (neg2 b85) b333 b285 b330 b282
  have b35 : v 35 := u18x1 (d13931 v h) b19 b62 b547 b575 b20 (neg2 b2) b21 b7 b194 b508 b443 b444 (neg2 b18) b476 b33 (neg2 b17) (neg2 b69)
  have b152 : v 152 := u6x4 (d9817 v h) b78 (neg2 b74) b154 b153 b26
  have b5 : ¬ v 5 := u4x1 h.g1.c92 (neg2 b2) (neg2 b34) (neg2 b35)
  have b30 : v 30 := u2x1 h.g9.c815 (neg2 b152)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b38 : ¬ v 38 := u4x3 h.g5.c436 (neg2 b27) (neg2 b30) (neg2 b35)
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  exact u6x6 (d9796 v h) b58 (neg2 b75) b124 b33 b123 b122

theorem d14891 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b25 : v 25 := u3x0 (d14794 v h) (neg2 b17) (neg2 b69)
  have b476 : ¬ v 476 := u3x0 (d14842 v h) (neg2 b17) (neg2 b69)
  have b20 : ¬ v 20 := u3x0 (d14878 v h) (neg2 b17) (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b352 : ¬ v 352 := u3x0 (d13653 v h) b208 (neg2 b69)
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b508 : ¬ v 508 := u6x2 (d10511 v h) b476 b475 b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b25) (neg2 b29)
  have b21 : ¬ v 21 := u4x1 h.g3.c312 (neg2 b17) (neg2 b25) (neg2 b29)
  have b304 : ¬ v 304 := u7x0 (d12715 v h) b207 (neg2 b36) b208 (neg2 b102) b242 (neg2 b69)
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b63 : ¬ v 63 := u9x0 (d14881 v h) b351 b303 b304 b10 b508 b352 b507 (neg2 b85)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b18 : v 18 := u3x0 (d14887 v h) (neg2 b17) (neg2 b69)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b89 : ¬ v 89 := u5x0 (d11592 v h) (neg2 b137) (neg2 b69) (neg2 b18) (neg2 b17)
  have b90 : ¬ v 90 := u5x0 (d11611 v h) (neg2 b69) (neg2 b137) (neg2 b17) (neg2 b18)
  have b26 : ¬ v 26 := u4x3 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b25)
  have b74 : v 74 := u4x0 (d9478 v h) b6 (neg2 b85) b4
  have b62 : ¬ v 62 := u9x0 (d14775 v h) b476 b90 b89 b346 b298 b297 b345 b475
  have b33 : v 33 := u3x0 (d14890 v h) (neg2 b17) (neg2 b69)
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b37 : ¬ v 37 := u4x3 h.g5.c424 (neg2 b25) (neg2 b29) (neg2 b33)
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b544 : v 544 := u8x4 (d12669 v h) b62 b475 b6 b8 b4 (neg2 b85) b20
  have b612 : v 612 := u10x3 (d14012 v h) (neg2 b102) (neg2 b379) b508 b34 b37 b10 b411 b507 b60
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b78 : ¬ v 78 := u2x1 h.g31.c2719 (neg2 b544)
  have b38 : v 38 := u3x2 h.g39.c3442 (neg2 b612) (neg2 b64)
  have b152 : v 152 := u6x4 (d9817 v h) b78 (neg2 b74) b154 b153 b26
  have b30 : ¬ v 30 := u4x1 h.g5.c425 (neg2 b25) (neg2 b33) (neg2 b38)
  exact u2x2 h.g9.c815 (neg2 b152) b30

theorem d14892 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 378 ∨ v 283 ∨ v 92 ∨ ¬ v 29 ∨ v 4 ∨ ¬ v 61 ∨ ¬ v 36 ∨ ¬ v 21 ∨ v 373 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inl z))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b78 : ¬ v 78 := u2x1 h.g27.c2403 b378
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b330 : ¬ v 330 := u2x0 h.g19.c1710 (neg2 b62)
  have b282 : ¬ v 282 := u2x0 h.g15.c1338 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b35 : v 35 := u3x2 h.g29.c2555 (neg2 b508) (neg2 b61)
  have b99 : v 99 := u14x0 (d14611 v h) b78 (neg2 b75) (neg2 b74) (neg2 b73) (neg2 b35) (neg2 b29) (neg2 b36) (neg2 b27) (neg2 b21) b18 (neg2 b20) b92 b148
  have b286 : ¬ v 286 := u3x0 h.g15.c1373 (neg2 b99) b4
  have b334 : ¬ v 334 := u3x0 h.g19.c1745 (neg2 b99) b4
  have b281 : ¬ v 281 := u7x2 (d10015 v h) b4 (neg2 b85) b286 b283 b282 b285
  have b329 : ¬ v 329 := u7x4 (d10071 v h) b4 (neg2 b85) b334 b331 b333 b330
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b374 : ¬ v 374 := u5x2 (d10501 v h) b414 b413 (neg2 b69) (neg2 b137)
  have b375 : ¬ v 375 := u4x0 (d12480 v h) (neg2 b137) (neg2 b69) b414
  have b411 : v 411 := u4x3 (d10417 v h) b60 b414 b413
  exact u7x7 (d14473 v h) (neg2 b508) b374 b375 (neg2 b411) b373 (neg2 b476) (neg2 b61)

theorem d14893 (v : Nat → Prop) (h : Inputs v) : v 378 ∨ v 6 ∨ v 10 ∨ ¬ v 63 ∨ v 4 ∨ ¬ v 61 ∨ ¬ v 36 ∨ v 8 ∨ ¬ v 21 ∨ v 25 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : ¬ v 378 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b29 : v 29 := u3x2 h.g27.c2430 (neg2 b476) (neg2 b63)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b283 : ¬ v 283 := u7x0 (d8814 v h) b10 b4 b136 (neg2 b29) (neg2 b61) b6
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b543 : ¬ v 543 := u3x0 h.g31.c2712 (neg2 b376) b4
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b78 : ¬ v 78 := u2x1 h.g27.c2403 b378
  have b508 : ¬ v 508 := u14x0 (d14892 v h) b378 b283 b92 (neg2 b29) b4 (neg2 b61) (neg2 b36) (neg2 b21) b373 (neg2 b20) (neg2 b476) b18 (neg2 b69)
  have b411 : v 411 := u10x0 (d13573 v h) (neg2 b63) b508 b8 b10 (neg2 b62) b543 b507 b4 (neg2 b85)
  have b91 : v 91 := u16x2 (d14476 v h) b18 (neg2 b36) (neg2 b29) b10 (neg2 b21) b508 b378 (neg2 b411) (neg2 b27) (neg2 b61) b33 (neg2 b20) b25 b92 (neg2 b69)
  have b5 : v 5 := u3x2 h.g10.c906 (neg2 b173) (neg2 b91)
  have b243 : ¬ v 243 := u3x0 (d14542 v h) (neg2 b91) (neg2 b173)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  exact u10x10 (d13384 v h) b99 b78 b18 b26 (neg2 b21) b148 (neg2 b29) b153 (neg2 b74) (neg2 b73)

theorem d14894 (v : Nat → Prop) (h : Inputs v) : ¬ v 99 ∨ ¬ v 35 ∨ ¬ v 378 ∨ v 283 ∨ v 6 ∨ v 4 ∨ ¬ v 36 ∨ v 8 ∨ ¬ v 62 ∨ ¬ v 85 ∨ v 333 ∨ v 285 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b285 : ¬ v 285 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b330 : ¬ v 330 := u2x0 h.g19.c1710 (neg2 b62)
  have b282 : ¬ v 282 := u2x0 h.g15.c1338 (neg2 b62)
  have b286 : ¬ v 286 := u3x0 h.g15.c1373 (neg2 b99) b4
  have b334 : ¬ v 334 := u3x0 h.g19.c1745 (neg2 b99) b4
  have b281 : ¬ v 281 := u7x2 (d10015 v h) b4 (neg2 b85) b286 b283 b282 b285
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b421 : ¬ v 421 := u2x0 h.g25.c2213 b281
  have b425 : ¬ v 425 := u2x0 h.g25.c2224 b281
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b331 : v 331 := u7x3 (d10071 v h) b4 (neg2 b85) b334 (neg2 b329) b333 b330
  have b51 : ¬ v 51 := u4x2 h.g6.c546 (neg2 b35) (neg2 b36) (neg2 b52)
  have b83 : v 83 := u2x1 h.g19.c1721 (neg2 b331)
  have b422 : ¬ v 422 := u2x0 h.g25.c2218 b51
  have b377 : v 377 := u2x0 h.g26.c2282 (neg2 b83)
  exact u5x5 (d9904 v h) b60 (neg2 b377) b6 b422 b421

theorem d14895 (v : Nat → Prop) (h : Inputs v) : v 281 ∨ ¬ v 377 ∨ ¬ v 35 ∨ ¬ v 378 ∨ v 6 ∨ ¬ v 36 ∨ v 8 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b281 : ¬ v 281 := fun z => rejected (Or.inl z)
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b421 : ¬ v 421 := u2x0 h.g25.c2213 b281
  have b425 : ¬ v 425 := u2x0 h.g25.c2224 b281
  have b422 : v 422 := u5x3 (d9904 v h) b60 (neg2 b377) b6 b421
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b51 : v 51 := u2x1 h.g25.c2218 (neg2 b422)
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  exact u4x4 h.g6.c546 (neg2 b35) (neg2 b36) (neg2 b51) (neg2 b52)

theorem d14896 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 10 ∨ ¬ v 63 ∨ v 4 ∨ ¬ v 444 ∨ ¬ v 36 ∨ v 8 ∨ ¬ v 21 ∨ v 25 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b29 : v 29 := u3x2 h.g27.c2430 (neg2 b476) (neg2 b63)
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b543 : ¬ v 543 := u3x0 h.g31.c2712 (neg2 b376) b4
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b282 : ¬ v 282 := u2x0 h.g15.c1338 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b283 : ¬ v 283 := u7x0 (d8814 v h) b10 b4 b136 (neg2 b29) (neg2 b61) b6
  have b378 : v 378 := u15x0 (d14893 v h) b6 b10 (neg2 b63) b4 (neg2 b61) (neg2 b36) b8 (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b35 : v 35 := u11x7 (d14153 v h) (neg2 b444) (neg2 b63) b10 b4 b543 b411 b8 (neg2 b62) b507 (neg2 b69)
  have b616 : ¬ v 616 := u5x0 (d14413 v h) (neg2 b36) (neg2 b35) (neg2 b62) (neg2 b61)
  have b99 : ¬ v 99 := u13x0 (d14894 v h) (neg2 b35) (neg2 b378) b283 b6 b4 (neg2 b36) b8 (neg2 b62) (neg2 b85) b333 b285 b60
  have b78 : v 78 := u14x1 (d14611 v h) b99 (neg2 b75) (neg2 b74) (neg2 b73) (neg2 b35) (neg2 b29) (neg2 b36) (neg2 b27) (neg2 b21) b18 (neg2 b20) b92 b148
  have b615 : ¬ v 615 := u2x0 h.g39.c3463 (neg2 b78)
  have b377 : v 377 := u2x0 h.g26.c2277 (neg2 b78)
  have b281 : v 281 := u8x0 (d14895 v h) (neg2 b377) (neg2 b35) (neg2 b378) b6 (neg2 b36) b8 b60
  have b546 : v 546 := u6x2 (d10140 v h) (neg2 b281) b4 b544 b543 (neg2 b85)
  have b578 : v 578 := u6x3 (d10200 v h) (neg2 b281) b18 b576 b575 (neg2 b93)
  have b286 : v 286 := u7x3 (d10015 v h) b4 (neg2 b85) (neg2 b281) b283 b282 b285
  have b353 : v 353 := u2x1 h.g31.c2735 (neg2 b546)
  have b329 : ¬ v 329 := u3x1 h.g31.c2737 (neg2 b546) b4
  have b103 : v 103 := u2x1 h.g15.c1371 (neg2 b286)
  have b22 : v 22 := u3x2 h.g35.c3079 (neg2 b578) (neg2 b353)
  have b426 : ¬ v 426 := u2x0 h.g25.c2227 b329
  have b46 : v 46 := u5x0 (d10282 v h) (neg2 b353) (neg2 b103) b615 b616
  have b425 : v 425 := u5x4 (d9909 v h) (neg2 b62) (neg2 b378) b8 b426
  have b44 : ¬ v 44 := u4x2 h.g4.c384 (neg2 b20) (neg2 b22) (neg2 b46)
  exact u2x2 h.g25.c2226 (neg2 b425) b44

theorem d14897 (v : Nat → Prop) (h : Inputs v) : v 411 ∨ v 378 ∨ ¬ v 6 ∨ v 10 ∨ ¬ v 63 ∨ v 4 ∨ ¬ v 444 ∨ ¬ v 36 ∨ v 8 ∨ ¬ v 21 ∨ v 373 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b411 : ¬ v 411 := fun z => rejected (Or.inl z)
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b81 : ¬ v 81 := u2x1 h.g27.c2406 b378
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b29 : v 29 := u3x2 h.g27.c2430 (neg2 b476) (neg2 b63)
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b608 : ¬ v 608 := u3x0 h.g38.c3399 (neg2 b62) b28
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b543 : ¬ v 543 := u3x0 h.g31.c2712 (neg2 b376) b4
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b508 : v 508 := u10x2 (d13573 v h) b411 (neg2 b63) b8 b10 (neg2 b62) b543 b507 b4 (neg2 b85)
  have b35 : v 35 := u11x7 (d14153 v h) (neg2 b444) (neg2 b63) b10 b4 b543 b411 b8 (neg2 b62) b507 (neg2 b69)
  have b92 : v 92 := u14x3 (d14892 v h) (neg2 b508) b378 b283 (neg2 b29) b4 (neg2 b61) (neg2 b36) (neg2 b21) b373 (neg2 b20) (neg2 b476) b18 (neg2 b69)
  have b243 : ¬ v 243 := u3x0 h.g13.c1183 (neg2 b92) b10
  have b208 : ¬ v 208 := u3x0 h.g12.c1045 (neg2 b92) b8
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b5 : v 5 := u19x16 (d14245 v h) b208 b10 b81 b608 b576 (neg2 b27) (neg2 b61) (neg2 b102) (neg2 b35) b8 (neg2 b3) b217 b575 b80 (neg2 b62) b33 (neg2 b6) (neg2 b69)
  have b7 : v 7 := u11x0 (d13868 v h) b80 (neg2 b62) (neg2 b21) b33 b8 b18 (neg2 b20) (neg2 b5) (neg2 b6) (neg2 b69)
  exact u15x15 (d13870 v h) b411 b373 (neg2 b61) (neg2 b7) (neg2 b62) b10 (neg2 b21) b507 b8 b4 (neg2 b2) (neg2 b137) (neg2 b20) (neg2 b5) (neg2 b69)

theorem d14898 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ v 508 ∨ ¬ v 411 ∨ v 378 ∨ v 10 ∨ ¬ v 29 ∨ ¬ v 27 ∨ ¬ v 61 ∨ ¬ v 36 ∨ v 8 ∨ ¬ v 21 ∨ v 25 ∨ ¬ v 20 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inl z))
  have b411 : v 411 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b118 : ¬ v 118 := u2x0 h.g8.c679 (neg2 b94)
  have b91 : v 91 := u16x2 (d14476 v h) b18 (neg2 b36) (neg2 b29) b10 (neg2 b21) b508 b378 (neg2 b411) (neg2 b27) (neg2 b61) b33 (neg2 b20) b25 b92 (neg2 b69)
  have b243 : v 243 := u11x0 (d14475 v h) b18 b118 (neg2 b29) b10 (neg2 b21) (neg2 b411) (neg2 b61) b25 b92 (neg2 b69)
  exact u3x3 (d14542 v h) (neg2 b243) (neg2 b91) (neg2 b173)

theorem d14899 (v : Nat → Prop) (h : Inputs v) : v 378 ∨ v 10 ∨ ¬ v 63 ∨ v 4 ∨ ¬ v 444 ∨ ¬ v 36 ∨ v 8 ∨ ¬ v 21 ∨ v 25 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : ¬ v 378 := fun z => rejected (Or.inl z)
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b6 : v 6 := u14x0 (d14896 v h) b10 (neg2 b63) b4 (neg2 b444) (neg2 b36) b8 (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b29 : v 29 := u3x2 h.g27.c2430 (neg2 b476) (neg2 b63)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b78 : ¬ v 78 := u2x1 h.g27.c2403 b378
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b411 : v 411 := u16x0 (d14897 v h) b378 (neg2 b6) b10 (neg2 b63) b4 (neg2 b444) (neg2 b36) b8 (neg2 b21) b373 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b375 : ¬ v 375 := u4x2 h.g40.c3561 (neg2 b69) (neg2 b137) (neg2 b411)
  have b374 : ¬ v 374 := u4x2 h.g40.c3560 (neg2 b69) (neg2 b137) (neg2 b411)
  have b508 : ¬ v 508 := u7x0 (d14473 v h) b374 b375 (neg2 b411) b373 (neg2 b476) (neg2 b61)
  have b208 : ¬ v 208 := u16x0 (d14898 v h) b508 (neg2 b411) b378 b10 (neg2 b29) (neg2 b27) (neg2 b61) (neg2 b36) b8 (neg2 b21) b25 (neg2 b20) b33 b18 (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  have b123 : v 123 := u6x4 (d9796 v h) b58 (neg2 b75) b124 b33 b122
  have b91 : v 91 := u2x1 h.g8.c692 (neg2 b123)
  have b95 : ¬ v 95 := u2x1 h.g8.c693 (neg2 b123)
  have b5 : v 5 := u3x2 h.g10.c906 (neg2 b173) (neg2 b91)
  exact u8x8 (d13623 v h) (neg2 b27) b95 b378 b252 (neg2 b29) (neg2 b5) (neg2 b6) b247

theorem d14900 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ ¬ v 94 ∨ v 411 ∨ v 576 ∨ v 580 ∨ ¬ v 29 ∨ v 4 ∨ v 544 ∨ ¬ v 21 ∨ v 579 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b543 : ¬ v 543 := u3x0 h.g31.c2712 (neg2 b376) b4
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b281 : ¬ v 281 := u15x0 (d14459 v h) (neg2 b94) b4 b543 b576 b580 (neg2 b29) (neg2 b21) b26 b575 b18 b544 b579 (neg2 b85) (neg2 b93)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b546 : ¬ v 546 := u3x0 h.g31.c2737 (neg2 b329) b4
  have b22 : v 22 := u10x8 (d12160 v h) (neg2 b329) b576 b543 b4 (neg2 b85) b18 b575 b544 (neg2 b93)
  have b582 : ¬ v 582 := u3x0 h.g35.c3116 (neg2 b329) b26
  have b305 : v 305 := u5x0 (d10135 v h) b546 b544 b543 (neg2 b85)
  have b30 : ¬ v 30 := u4x3 h.g4.c331 (neg2 b21) (neg2 b22) (neg2 b29)
  exact u6x6 (d10211 v h) b30 (neg2 b305) b582 b579 (neg2 b94) b580

theorem d14901 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 13 ∨ v 9 ∨ ¬ v 14 ∨ v 91 ∨ ¬ v 95 ∨ ¬ v 94 ∨ ¬ v 35 ∨ ¬ v 508 ∨ ¬ v 378 ∨ ¬ v 63 ∨ v 543 ∨ ¬ v 444 ∨ v 37 ∨ v 544 ∨ ¬ v 21 ∨ v 25 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 138 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b1 : ¬ v 1 := u4x0 h.g0.c6 (neg2 b13) (neg2 b3) (neg2 b14)
  have b29 : v 29 := u3x2 h.g27.c2430 (neg2 b476) (neg2 b63)
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b379 : ¬ v 379 := u10x0 (d14595 v h) (neg2 b378) (neg2 b63) b9 b37 (neg2 b21) b7 b59 b33 (neg2 b20)
  have b58 : v 58 := u22x1 (d14401 v h) (neg2 b378) (neg2 b94) (neg2 b14) (neg2 b95) (neg2 b13) (neg2 b35) (neg2 b508) (neg2 b29) (neg2 b21) b91 b543 b7 b1 (neg2 b476) b544 (neg2 b444) b33 (neg2 b20) b25 b138 (neg2 b69)
  exact u2x2 h.g29.c2528 b379 (neg2 b58)

theorem d14902 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ ¬ v 7 ∨ v 1 ∨ v 34 ∨ v 5 ∨ v 321 ∨ v 158 ∨ v 118 ∨ v 78 ∨ ¬ v 35 ∨ ¬ v 378 ∨ ¬ v 6 ∨ v 620 ∨ ¬ v 29 ∨ ¬ v 27 ∨ ¬ v 61 ∨ ¬ v 36 ∨ ¬ v 21 ∨ v 59 ∨ v 25 ∨ ¬ v 20 ∨ ¬ v 62 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b321 : ¬ v 321 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b620 : ¬ v 620 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))
  have b324 : ¬ v 324 := u2x0 h.g19.c1665 (neg2 b62)
  have b318 : ¬ v 318 := u2x0 h.g18.c1610 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b24 : ¬ v 24 := u4x1 h.g4.c358 (neg2 b20) (neg2 b36) (neg2 b40)
  have b16 : ¬ v 16 := u4x1 h.g2.c242 (neg2 b6) (neg2 b35) (neg2 b40)
  have b15 : ¬ v 15 := u4x1 h.g1.c106 (neg2 b7) (neg2 b36) (neg2 b40)
  have b149 : ¬ v 149 := u2x0 h.g9.c807 b24
  have b58 : v 58 := u18x2 (d14263 v h) b78 b34 b25 (neg2 b29) (neg2 b27) (neg2 b36) b158 (neg2 b21) b149 (neg2 b35) b18 (neg2 b20) (neg2 b75) (neg2 b74) (neg2 b73) b118 b148
  have b619 : ¬ v 619 := u2x0 h.g39.c3504 (neg2 b58)
  have b328 : v 328 := u17x0 (d14260 v h) b1 (neg2 b58) b59 (neg2 b61) (neg2 b29) (neg2 b27) (neg2 b36) b327 (neg2 b21) (neg2 b378) (neg2 b35) (neg2 b137) (neg2 b20) b324 b5 (neg2 b69)
  have b319 : ¬ v 319 := u3x0 h.g18.c1623 (neg2 b58) b15
  have b104 : v 104 := u2x1 h.g19.c1698 (neg2 b328)
  have b317 : ¬ v 317 := u6x2 (d10057 v h) b16 (neg2 b85) b318 b319 b321
  exact u4x4 (d10287 v h) b317 (neg2 b104) b620 b619

theorem d14903 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ v 78 ∨ v 10 ∨ ¬ v 63 ∨ v 4 ∨ ¬ v 444 ∨ ¬ v 36 ∨ v 8 ∨ ¬ v 21 ∨ v 25 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b543 : ¬ v 543 := u3x0 h.g31.c2712 (neg2 b376) b4
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b378 : v 378 := u14x0 (d14899 v h) b10 (neg2 b63) b4 (neg2 b444) (neg2 b36) b8 (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b508 : v 508 := u10x2 (d13573 v h) b411 (neg2 b63) b8 b10 (neg2 b62) b543 b507 b4 (neg2 b85)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b35 : v 35 := u11x7 (d14153 v h) (neg2 b444) (neg2 b63) b10 b4 b543 b411 b8 (neg2 b62) b507 (neg2 b69)
  have b6 : v 6 := u14x0 (d14896 v h) b10 (neg2 b63) b4 (neg2 b444) (neg2 b36) b8 (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b29 : v 29 := u3x2 h.g27.c2430 (neg2 b476) (neg2 b63)
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b580 : ¬ v 580 := u3x0 h.g35.c3102 (neg2 b62) b28
  have b620 : ¬ v 620 := u5x0 (d14395 v h) (neg2 b63) (neg2 b21) (neg2 b62) (neg2 b20)
  have b540 : ¬ v 540 := u5x0 (d14227 v h) (neg2 b63) (neg2 b21) (neg2 b20) (neg2 b62)
  have b599 : ¬ v 599 := u3x0 h.g37.c3306 (neg2 b376) b4
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b600 : ¬ v 600 := u3x0 h.g37.c3317 (neg2 b62) b8
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b579 : ¬ v 579 := u2x0 (d8417 v h) b25
  have b318 : ¬ v 318 := u2x0 h.g18.c1610 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b118 : ¬ v 118 := u2x0 h.g8.c679 (neg2 b94)
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b99 : v 99 := u14x0 (d14611 v h) b78 (neg2 b75) (neg2 b74) (neg2 b73) (neg2 b35) (neg2 b29) (neg2 b36) (neg2 b27) (neg2 b21) b18 (neg2 b20) b92 b148
  have b219 : ¬ v 219 := u2x0 h.g12.c1082 (neg2 b99)
  have b243 : v 243 := u5x2 (d10005 v h) (neg2 b99) b10 b242 b241
  have b218 : v 218 := u6x2 (d9860 v h) b80 (neg2 b72) b219 b8 b217
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b96 : ¬ v 96 := u5x0 (d11647 v h) (neg2 b208) (neg2 b243) (neg2 b20) (neg2 b21)
  have b91 : ¬ v 91 := u3x1 (d14542 v h) (neg2 b243) (neg2 b173)
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b321 : ¬ v 321 := u2x0 h.g18.c1636 b96
  have b26 : v 26 := u12x0 (d14900 v h) (neg2 b94) b411 b576 b580 (neg2 b29) b4 b544 (neg2 b21) b579 b18 (neg2 b69)
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b34 : ¬ v 34 := u4x2 h.g5.c428 (neg2 b26) (neg2 b27) (neg2 b35)
  have b102 : ¬ v 102 := u15x0 (d14271 v h) b327 b279 (neg2 b27) (neg2 b14) (neg2 b35) b8 b19 b18 (neg2 b20) (neg2 b476) b33 b5 (neg2 b6) (neg2 b69)
  have b249 : ¬ v 249 := u2x0 h.g13.c1205 b102
  have b248 : v 248 := u6x2 (d9880 v h) b81 (neg2 b57) b249 b9 b247
  have b13 : v 13 := u2x1 h.g13.c1204 (neg2 b248)
  have b1 : ¬ v 1 := u4x0 h.g0.c6 (neg2 b13) (neg2 b3) (neg2 b14)
  have b7 : v 7 := u22x0 (d14901 v h) (neg2 b13) b9 (neg2 b14) b91 (neg2 b95) (neg2 b94) (neg2 b35) (neg2 b508) (neg2 b378) (neg2 b63) b543 (neg2 b444) b37 b544 (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b138 (neg2 b69)
  have b40 : ¬ v 40 := u24x0 (d14902 v h) (neg2 b7) b1 b34 b5 b321 b158 b118 b78 (neg2 b35) (neg2 b378) (neg2 b6) b620 (neg2 b29) (neg2 b27) (neg2 b61) (neg2 b36) (neg2 b21) b59 b25 (neg2 b20) (neg2 b62) b18 (neg2 b69)
  have b124 : ¬ v 124 := u2x0 h.g8.c697 b40
  have b159 : ¬ v 159 := u2x0 h.g9.c835 b40
  have b66 : ¬ v 66 := u3x1 h.g29.c2559 (neg2 b508) b40
  have b149 : v 149 := u12x2 (d14035 v h) (neg2 b36) b159 b158 (neg2 b20) (neg2 b75) (neg2 b73) b78 (neg2 b7) (neg2 b2) b18 b148
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b24 : v 24 := u2x1 h.g9.c807 (neg2 b149)
  have b32 : ¬ v 32 := u4x3 h.g4.c333 (neg2 b21) (neg2 b24) (neg2 b29)
  have b15 : ¬ v 15 := u4x1 h.g0.c50 (neg2 b7) (neg2 b20) (neg2 b24)
  have b119 : ¬ v 119 := u2x0 h.g8.c683 b32
  have b365 : ¬ v 365 := u7x0 (d12670 v h) b540 (neg2 b382) b15 b59 b1 (neg2 b84)
  have b58 : v 58 := u10x0 (d14242 v h) b119 b25 (neg2 b27) b124 (neg2 b35) (neg2 b75) (neg2 b74) b33 b91
  have b602 : ¬ v 602 := u2x0 h.g37.c3329 b365
  have b319 : ¬ v 319 := u3x0 h.g18.c1623 (neg2 b58) b15
  have b317 : v 317 := u5x0 (d10247 v h) b602 b600 (neg2 b99) b599
  exact u6x6 (d10059 v h) b15 (neg2 b84) (neg2 b317) b318 b319 b321

theorem d14904 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 411 ∨ ¬ v 6 ∨ v 10 ∨ v 4 ∨ ¬ v 61 ∨ v 8 ∨ ¬ v 21 ∨ v 373 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b7 : v 7 := u11x0 (d13868 v h) b80 (neg2 b62) (neg2 b21) b33 b8 b18 (neg2 b20) (neg2 b5) (neg2 b6) (neg2 b69)
  exact u15x15 (d13870 v h) b411 b373 (neg2 b61) (neg2 b7) (neg2 b62) b10 (neg2 b21) b507 b8 b4 (neg2 b2) (neg2 b137) (neg2 b20) (neg2 b5) (neg2 b69)

theorem d14905 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 124 ∨ ¬ v 78 ∨ v 596 ∨ v 91 ∨ ¬ v 35 ∨ ¬ v 6 ∨ v 576 ∨ ¬ v 29 ∨ v 543 ∨ ¬ v 27 ∨ ¬ v 36 ∨ v 544 ∨ ¬ v 21 ∨ v 25 ∨ ¬ v 20 ∨ ¬ v 62 ∨ v 33 ∨ ¬ v 85 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : ¬ v 58 := fun z => rejected (Or.inl z)
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b596 : ¬ v 596 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b595 : ¬ v 595 := u2x0 h.g37.c3258 (neg2 b78)
  have b366 : ¬ v 366 := u2x0 h.g22.c1982 (neg2 b62)
  have b318 : ¬ v 318 := u2x0 h.g18.c1610 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b24 : v 24 := u23x9 (d14265 v h) (neg2 b78) b595 b58 b596 b576 b25 (neg2 b27) (neg2 b36) b543 (neg2 b35) b544 (neg2 b85) b575 (neg2 b20) b366 b318 (neg2 b75) (neg2 b74) b33 b91 (neg2 b6) (neg2 b93)
  have b119 : v 119 := u10x1 (d14242 v h) b58 b25 (neg2 b27) b124 (neg2 b35) (neg2 b75) (neg2 b74) b33 b91
  have b32 : ¬ v 32 := u4x3 h.g4.c333 (neg2 b21) (neg2 b24) (neg2 b29)
  exact u2x2 h.g8.c683 (neg2 b119) b32

theorem d14906 (v : Nat → Prop) (h : Inputs v) : v 24 ∨ ¬ v 317 ∨ ¬ v 78 ∨ v 616 ∨ v 576 ∨ v 4 ∨ v 282 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : ¬ v 24 := fun z => rejected (Or.inl z)
  have b317 : v 317 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b616 : ¬ v 616 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b282 : ¬ v 282 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b615 : ¬ v 615 := u2x0 h.g39.c3463 (neg2 b78)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b578 : v 578 := u6x3 (d10205 v h) b24 (neg2 b317) b576 b575 (neg2 b93)
  have b329 : ¬ v 329 := u3x1 h.g35.c3075 (neg2 b578) b18
  have b365 : ¬ v 365 := u3x1 h.g35.c3080 (neg2 b578) b24
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b103 : ¬ v 103 := u4x1 (d10279 v h) b365 b615 b616
  have b286 : v 286 := u7x1 (d12166 v h) (neg2 b78) b4 b285 b414 (neg2 b85) b282
  exact u2x2 h.g15.c1371 (neg2 b286) b103

theorem d14907 (v : Nat → Prop) (h : Inputs v) : ¬ v 317 ∨ ¬ v 58 ∨ v 321 ∨ ¬ v 7 ∨ ¬ v 78 ∨ v 616 ∨ v 576 ∨ v 4 ∨ ¬ v 20 ∨ ¬ v 62 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b317 : v 317 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b321 : ¬ v 321 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b616 : ¬ v 616 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b318 : ¬ v 318 := u2x0 h.g18.c1610 (neg2 b62)
  have b282 : ¬ v 282 := u2x0 h.g15.c1338 (neg2 b62)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b24 : v 24 := u9x0 (d14906 v h) (neg2 b317) (neg2 b78) b616 b576 b4 b282 b18 (neg2 b69)
  have b15 : ¬ v 15 := u4x1 h.g0.c50 (neg2 b7) (neg2 b20) (neg2 b24)
  have b319 : ¬ v 319 := u3x0 h.g18.c1623 (neg2 b58) b15
  exact u6x6 (d10059 v h) b15 (neg2 b84) (neg2 b317) b318 b319 b321

theorem d14908 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ v 10 ∨ ¬ v 63 ∨ v 4 ∨ ¬ v 444 ∨ ¬ v 36 ∨ v 8 ∨ ¬ v 21 ∨ v 25 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b6 : v 6 := u14x0 (d14896 v h) b10 (neg2 b63) b4 (neg2 b444) (neg2 b36) b8 (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b378 : v 378 := u14x0 (d14899 v h) b10 (neg2 b63) b4 (neg2 b444) (neg2 b36) b8 (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b5 : ¬ v 5 := u14x0 (d14904 v h) b411 (neg2 b6) b10 b4 (neg2 b61) b8 (neg2 b21) b373 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b596 : ¬ v 596 := u3x0 h.g37.c3275 (neg2 b61) b5
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b543 : ¬ v 543 := u3x0 h.g31.c2712 (neg2 b376) b4
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b35 : v 35 := u11x7 (d14153 v h) (neg2 b444) (neg2 b63) b10 b4 b543 b411 b8 (neg2 b62) b507 (neg2 b69)
  have b616 : ¬ v 616 := u5x0 (d14413 v h) (neg2 b36) (neg2 b35) (neg2 b62) (neg2 b61)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b508 : v 508 := u10x2 (d13573 v h) b411 (neg2 b63) b8 b10 (neg2 b62) b543 b507 b4 (neg2 b85)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b29 : v 29 := u3x2 h.g27.c2430 (neg2 b476) (neg2 b63)
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b580 : ¬ v 580 := u3x0 h.g35.c3102 (neg2 b62) b28
  have b620 : ¬ v 620 := u5x0 (d14395 v h) (neg2 b63) (neg2 b21) (neg2 b62) (neg2 b20)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b579 : ¬ v 579 := u2x0 (d8417 v h) b25
  have b366 : ¬ v 366 := u2x0 h.g22.c1982 (neg2 b62)
  have b330 : ¬ v 330 := u2x0 h.g19.c1710 (neg2 b62)
  have b77 : v 77 := u2x0 h.g18.c1655 (neg2 b62)
  have b318 : ¬ v 318 := u2x0 h.g18.c1610 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b76 : v 76 := u2x0 h.g14.c1283 (neg2 b62)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b272 : ¬ v 272 := u2x0 h.g14.c1269 b88
  have b267 : ¬ v 267 := u2x0 h.g14.c1255 b88
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b78 : v 78 := u15x1 (d14903 v h) (neg2 b208) b10 (neg2 b63) b4 (neg2 b444) (neg2 b36) b8 (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b26 : v 26 := u12x0 (d14900 v h) (neg2 b94) b411 b576 b580 (neg2 b29) b4 b544 (neg2 b21) b579 b18 (neg2 b69)
  have b377 : v 377 := u2x0 h.g26.c2277 (neg2 b78)
  have b379 : v 379 := u2x0 h.g29.c2529 (neg2 b78)
  have b595 : ¬ v 595 := u2x0 h.g37.c3258 (neg2 b78)
  have b619 : ¬ v 619 := u2x0 h.g39.c3505 (neg2 b78)
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b34 : ¬ v 34 := u4x2 h.g5.c428 (neg2 b26) (neg2 b27) (neg2 b35)
  have b95 : v 95 := u15x0 (d14240 v h) (neg2 b377) (neg2 b29) b10 b81 (neg2 b27) (neg2 b61) (neg2 b77) (neg2 b72) (neg2 b76) b272 b267 b252 b5 (neg2 b6)
  have b7 : v 7 := u10x6 (d14595 v h) (neg2 b379) (neg2 b378) (neg2 b63) b9 b37 (neg2 b21) b59 b33 (neg2 b20)
  have b243 : v 243 := u10x0 (d14437 v h) b4 b34 (neg2 b36) b10 b18 (neg2 b61) (neg2 b20) b92 (neg2 b69)
  have b369 : ¬ v 369 := u5x0 (d14422 v h) (neg2 b95) (neg2 b36) (neg2 b20) (neg2 b93)
  have b96 : ¬ v 96 := u5x0 (d11647 v h) (neg2 b208) (neg2 b243) (neg2 b20) (neg2 b21)
  have b321 : ¬ v 321 := u2x0 h.g18.c1636 b96
  have b124 : ¬ v 124 := u11x0 (d14264 v h) (neg2 b78) b595 b596 b369 b321 (neg2 b35) (neg2 b85) b366 b318 (neg2 b6)
  have b58 : v 58 := u20x0 (d14905 v h) b124 (neg2 b78) b596 b91 (neg2 b35) (neg2 b6) b576 (neg2 b29) b543 (neg2 b27) (neg2 b36) b544 (neg2 b21) b25 (neg2 b20) (neg2 b62) b33 (neg2 b85) (neg2 b69)
  have b317 : ¬ v 317 := u12x0 (d14907 v h) (neg2 b58) b321 (neg2 b7) (neg2 b78) b616 b576 b4 (neg2 b20) (neg2 b62) b18 (neg2 b69)
  have b104 : ¬ v 104 := u4x1 (d10287 v h) b317 b620 b619
  have b334 : ¬ v 334 := u2x0 h.g19.c1743 b104
  have b329 : ¬ v 329 := u7x4 (d10071 v h) b4 (neg2 b85) b334 b331 b333 b330
  have b426 : ¬ v 426 := u2x0 h.g25.c2227 b329
  have b430 : ¬ v 430 := u2x0 h.g25.c2238 b329
  have b425 : v 425 := u5x4 (d9909 v h) (neg2 b62) (neg2 b378) b8 b426
  have b429 : v 429 := u5x4 (d9912 v h) b60 (neg2 b379) b10 b430
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b45 : v 45 := u2x1 h.g25.c2237 (neg2 b429)
  exact u4x4 h.g4.c383 (neg2 b20) (neg2 b21) (neg2 b44) (neg2 b45)

theorem d14909 (v : Nat → Prop) (h : Inputs v) : v 10 ∨ ¬ v 63 ∨ v 4 ∨ ¬ v 444 ∨ ¬ v 36 ∨ v 8 ∨ ¬ v 21 ∨ v 25 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : ¬ v 10 := fun z => rejected (Or.inl z)
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b29 : v 29 := u3x2 h.g27.c2430 (neg2 b476) (neg2 b63)
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b608 : ¬ v 608 := u3x0 h.g38.c3399 (neg2 b62) b28
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b543 : ¬ v 543 := u3x0 h.g31.c2712 (neg2 b376) b4
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b6 : v 6 := u14x0 (d14896 v h) b10 (neg2 b63) b4 (neg2 b444) (neg2 b36) b8 (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b378 : v 378 := u14x0 (d14899 v h) b10 (neg2 b63) b4 (neg2 b444) (neg2 b36) b8 (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b508 : v 508 := u10x2 (d13573 v h) b411 (neg2 b63) b8 b10 (neg2 b62) b543 b507 b4 (neg2 b85)
  have b35 : v 35 := u11x7 (d14153 v h) (neg2 b444) (neg2 b63) b10 b4 b543 b411 b8 (neg2 b62) b507 (neg2 b69)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b5 : ¬ v 5 := u14x0 (d14904 v h) b411 (neg2 b6) b10 b4 (neg2 b61) b8 (neg2 b21) b373 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b208 : ¬ v 208 := u14x0 (d14908 v h) b10 (neg2 b63) b4 (neg2 b444) (neg2 b36) b8 (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : ¬ v 102 := u19x7 (d14245 v h) b208 b10 b81 b608 b576 (neg2 b27) (neg2 b61) (neg2 b35) b8 (neg2 b3) b217 b575 b80 (neg2 b62) b33 b5 (neg2 b6) (neg2 b69)
  exact u4x4 (d10000 v h) b102 b243 b242 b241

theorem d14910 (v : Nat → Prop) (h : Inputs v) : v 411 ∨ v 378 ∨ v 6 ∨ ¬ v 29 ∨ v 4 ∨ ¬ v 27 ∨ ¬ v 444 ∨ ¬ v 36 ∨ ¬ v 21 ∨ v 25 ∨ ¬ v 20 ∨ ¬ v 62 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b411 : ¬ v 411 := fun z => rejected (Or.inl z)
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b26 : v 26 := u15x1 (d14424 v h) b378 b283 b4 (neg2 b29) (neg2 b21) b333 b285 b18 b411 (neg2 b61) (neg2 b85) b153 b6 b148
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b35 : ¬ v 35 := u15x1 (d14441 v h) b378 (neg2 b36) (neg2 b29) (neg2 b21) b5 b18 b411 (neg2 b27) (neg2 b444) b33 (neg2 b20) b25 b6 (neg2 b69)
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b98 : ¬ v 98 := u5x0 (d10004 v h) b9 b243 b242 b241
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  exact u4x4 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36) (neg2 b38)

theorem d14911 (v : Nat → Prop) (h : Inputs v) : ¬ v 243 ∨ v 9 ∨ ¬ v 35 ∨ v 508 ∨ v 58 ∨ ¬ v 63 ∨ ¬ v 27 ∨ ¬ v 61 ∨ v 37 ∨ v 25 ∨ ¬ v 62 ∨ v 33 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b243 : v 243 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b301 : ¬ v 301 := u2x0 h.g17.c1485 (neg2 b63)
  have b349 : ¬ v 349 := u2x0 h.g21.c1857 (neg2 b63)
  have b348 : ¬ v 348 := u2x0 h.g21.c1845 (neg2 b62)
  have b300 : ¬ v 300 := u2x0 h.g17.c1473 (neg2 b62)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b91 : ¬ v 91 := u3x1 (d14542 v h) (neg2 b243) (neg2 b173)
  have b303 : ¬ v 303 := u3x0 h.g17.c1504 (neg2 b95) b37
  have b351 : ¬ v 351 := u3x0 h.g21.c1876 (neg2 b95) b37
  have b98 : v 98 := u8x0 (d14397 v h) b58 (neg2 b35) b91 (neg2 b27) (neg2 b61) b33 b25
  have b352 : ¬ v 352 := u3x0 h.g21.c1879 (neg2 b98) b9
  have b304 : ¬ v 304 := u3x0 h.g17.c1507 (neg2 b98) b9
  have b347 : ¬ v 347 := u7x3 (d10092 v h) b9 (neg2 b84) b352 b349 b351 b348
  have b299 : ¬ v 299 := u7x2 (d10036 v h) b9 (neg2 b84) b301 b300 b303 b304
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  exact u2x2 h.g29.c2560 (neg2 b509) b299

theorem d14913 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ ¬ v 29 ∨ ¬ v 444 ∨ ¬ v 21 ∨ ¬ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b30 : v 30 := u3x2 h.g28.c2431 (neg2 b476) (neg2 b64)
  have b22 : v 22 := u3x2 h.g26.c2305 (neg2 b444) (neg2 b64)
  exact u4x4 h.g4.c331 (neg2 b21) (neg2 b22) (neg2 b29) (neg2 b30)

theorem d14914 (v : Nat → Prop) (h : Inputs v) : v 378 ∨ ¬ v 10 ∨ ¬ v 63 ∨ v 4 ∨ ¬ v 444 ∨ ¬ v 36 ∨ ¬ v 21 ∨ v 25 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : ¬ v 378 := fun z => rejected (Or.inl z)
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b29 : v 29 := u3x2 h.g27.c2430 (neg2 b476) (neg2 b63)
  have b64 : ¬ v 64 := u5x0 (d14913 v h) (neg2 b29) (neg2 b444) (neg2 b21) (neg2 b476)
  have b380 : v 380 := u2x0 h.g30.c2653 b64
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b6 : ¬ v 6 := u4x0 h.g2.c211 (neg2 b10) (neg2 b27) (neg2 b29)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b508 : ¬ v 508 := u14x0 (d14892 v h) b378 b283 b92 (neg2 b29) b4 (neg2 b61) (neg2 b36) (neg2 b21) b373 (neg2 b20) (neg2 b476) b18 (neg2 b69)
  have b411 : v 411 := u15x0 (d14910 v h) b378 b6 (neg2 b29) b4 (neg2 b27) (neg2 b444) (neg2 b36) (neg2 b21) b25 (neg2 b20) (neg2 b62) b33 b18 (neg2 b69)
  have b375 : ¬ v 375 := u4x2 h.g40.c3561 (neg2 b69) (neg2 b137) (neg2 b411)
  have b374 : ¬ v 374 := u4x2 h.g40.c3560 (neg2 b69) (neg2 b137) (neg2 b411)
  have b12 : v 12 := u3x2 h.g24.c2170 (neg2 b411) (neg2 b380)
  have b11 : v 11 := u5x0 (d10303 v h) (neg2 b380) b374 b375 b373
  have b22 : ¬ v 22 := u4x3 h.g2.c191 (neg2 b10) (neg2 b12) (neg2 b21)
  have b9 : ¬ v 9 := u4x0 h.g0.c23 (neg2 b11) (neg2 b10) (neg2 b12)
  have b112 : ¬ v 112 := u2x0 h.g7.c663 b22
  have b114 : v 114 := u6x2 (d9788 v h) b58 (neg2 b73) b113 b17 b112
  have b98 : v 98 := u2x1 h.g7.c667 (neg2 b114)
  have b243 : v 243 := u5x2 (d10004 v h) (neg2 b98) b9 b242 b241
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b35 : ¬ v 35 := u13x2 (d14911 v h) (neg2 b243) b9 b508 b58 (neg2 b63) (neg2 b27) (neg2 b61) b37 b25 (neg2 b62) b33 (neg2 b69)
  exact u3x3 h.g10.c909 (neg2 b173) (neg2 b95) b35

theorem d14915 (v : Nat → Prop) (h : Inputs v) : ¬ v 281 ∨ v 34 ∨ ¬ v 95 ∨ v 576 ∨ v 584 ∨ v 4 ∨ ¬ v 36 ∨ v 544 ∨ ¬ v 20 ∨ v 583 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b584 : ¬ v 584 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b543 : ¬ v 543 := u3x0 h.g31.c2712 (neg2 b376) b4
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b546 : v 546 := u6x2 (d10140 v h) (neg2 b281) b4 b544 b543 (neg2 b85)
  have b578 : v 578 := u6x3 (d10200 v h) (neg2 b281) b18 b576 b575 (neg2 b93)
  have b586 : v 586 := u6x2 (d10221 v h) (neg2 b281) b34 (neg2 b95) b584 b583
  have b353 : v 353 := u2x1 h.g31.c2735 (neg2 b546)
  have b22 : v 22 := u3x2 h.g35.c3079 (neg2 b578) (neg2 b353)
  have b38 : v 38 := u3x2 h.g36.c3161 (neg2 b586) (neg2 b353)
  exact u4x4 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36) (neg2 b38)

theorem d14916 (v : Nat → Prop) (h : Inputs v) : v 377 ∨ ¬ v 35 ∨ ¬ v 378 ∨ v 6 ∨ ¬ v 29 ∨ v 4 ∨ ¬ v 27 ∨ ¬ v 36 ∨ v 8 ∨ ¬ v 21 ∨ ¬ v 20 ∨ ¬ v 62 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b377 : ¬ v 377 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b82 : ¬ v 82 := u2x1 h.g26.c2281 b377
  have b78 : ¬ v 78 := u2x1 h.g26.c2277 b377
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b99 : v 99 := u14x0 (d14611 v h) b78 (neg2 b75) (neg2 b74) (neg2 b73) (neg2 b35) (neg2 b29) (neg2 b36) (neg2 b27) (neg2 b21) b18 (neg2 b20) b92 b148
  exact u13x13 (d14894 v h) (neg2 b99) (neg2 b35) (neg2 b378) b283 b6 b4 (neg2 b36) b8 (neg2 b62) (neg2 b85) b333 b285 b60

theorem d14917 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 378 ∨ v 6 ∨ ¬ v 29 ∨ v 4 ∨ ¬ v 27 ∨ ¬ v 36 ∨ v 8 ∨ ¬ v 21 ∨ ¬ v 20 ∨ ¬ v 62 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b543 : ¬ v 543 := u3x0 h.g31.c2712 (neg2 b376) b4
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b377 : v 377 := u14x0 (d14916 v h) (neg2 b35) (neg2 b378) b6 (neg2 b29) b4 (neg2 b27) (neg2 b36) b8 (neg2 b21) (neg2 b20) (neg2 b62) b18 (neg2 b69)
  have b281 : v 281 := u8x0 (d14895 v h) (neg2 b377) (neg2 b35) (neg2 b378) b6 (neg2 b36) b8 b60
  have b546 : v 546 := u6x2 (d10140 v h) (neg2 b281) b4 b544 b543 (neg2 b85)
  have b329 : ¬ v 329 := u3x1 h.g31.c2737 (neg2 b546) b4
  have b422 : ¬ v 422 := u2x0 h.g25.c2216 b329
  have b426 : ¬ v 426 := u2x0 h.g25.c2227 b329
  have b421 : v 421 := u5x4 (d9904 v h) b60 (neg2 b377) b6 b422
  have b425 : v 425 := u5x4 (d9909 v h) (neg2 b62) (neg2 b378) b8 b426
  have b43 : v 43 := u2x1 h.g25.c2215 (neg2 b421)
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  exact u4x4 h.g6.c518 (neg2 b35) (neg2 b36) (neg2 b43) (neg2 b44)

theorem d14918 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 35 ∨ ¬ v 378 ∨ v 612 ∨ v 540 ∨ ¬ v 29 ∨ v 4 ∨ ¬ v 27 ∨ ¬ v 444 ∨ ¬ v 36 ∨ v 8 ∨ ¬ v 21 ∨ v 59 ∨ ¬ v 20 ∨ ¬ v 62 ∨ v 33 ∨ v 138 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b193 : v 193 := u5x1 (d8224 v h) b35 b172 b192 (neg2 b444)
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b508 : ¬ v 508 := u3x0 h.g29.c2555 (neg2 b61) b35
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b7 : v 7 := u14x3 (d14453 v h) b35 (neg2 b378) (neg2 b36) b508 (neg2 b21) b123 b192 b59 (neg2 b444) b33 (neg2 b20) b172 (neg2 b69)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b13 : ¬ v 13 := u4x1 h.g1.c105 (neg2 b7) (neg2 b36) (neg2 b39)
  have b347 : v 347 := u9x2 (d13822 v h) b508 b612 b37 b34 (neg2 b102) b411 b507 b60
  have b509 : v 509 := u12x2 (d12964 v h) (neg2 b378) b507 b612 b508 b34 b8 (neg2 b62) b544 b4 (neg2 b85) (neg2 b102)
  have b539 : ¬ v 539 := u2x1 (d11127 v h) b13
  have b299 : ¬ v 299 := u6x2 (d11689 v h) b9 (neg2 b347) b540 b539 (neg2 b84)
  exact u2x2 h.g29.c2560 (neg2 b509) b299

theorem d14919 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ v 4 ∨ ¬ v 444 ∨ ¬ v 36 ∨ v 8 ∨ ¬ v 21 ∨ v 25 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b579 : ¬ v 579 := u2x0 (d8417 v h) b25
  have b330 : ¬ v 330 := u2x0 h.g19.c1710 (neg2 b62)
  have b282 : ¬ v 282 := u2x0 h.g15.c1338 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b29 : v 29 := u3x2 h.g27.c2430 (neg2 b476) (neg2 b63)
  have b540 : ¬ v 540 := u5x0 (d14227 v h) (neg2 b63) (neg2 b21) (neg2 b20) (neg2 b62)
  have b612 : ¬ v 612 := u3x0 h.g39.c3441 (neg2 b63) b37
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  have b580 : ¬ v 580 := u3x0 h.g35.c3102 (neg2 b62) b28
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b10 : v 10 := u13x0 (d14909 v h) (neg2 b63) b4 (neg2 b444) (neg2 b36) b8 (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b6 : ¬ v 6 := u4x0 h.g2.c211 (neg2 b10) (neg2 b27) (neg2 b29)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b378 : v 378 := u13x0 (d14914 v h) (neg2 b10) (neg2 b63) b4 (neg2 b444) (neg2 b36) (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b35 : ¬ v 35 := u13x0 (d14917 v h) (neg2 b378) b6 (neg2 b29) b4 (neg2 b27) (neg2 b36) b8 (neg2 b21) (neg2 b20) (neg2 b62) b18 (neg2 b69)
  have b26 : ¬ v 26 := u18x0 (d14918 v h) b35 (neg2 b378) b612 b540 (neg2 b29) b4 (neg2 b27) (neg2 b444) (neg2 b36) b8 (neg2 b21) b59 (neg2 b20) (neg2 b62) b33 b138 (neg2 b69)
  have b94 : ¬ v 94 := u12x1 (d14900 v h) b26 b411 b576 b580 (neg2 b29) b4 b544 (neg2 b21) b579 b18 (neg2 b69)
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b78 : ¬ v 78 := u9x1 (d14246 v h) (neg2 b101) b26 b4 (neg2 b85) b333 b285 b330 b282
  exact u10x10 (d13384 v h) b99 b78 b18 b26 (neg2 b21) b148 (neg2 b29) b153 (neg2 b74) (neg2 b73)

theorem d14920 (v : Nat → Prop) (h : Inputs v) : ¬ v 411 ∨ ¬ v 380 ∨ ¬ v 10 ∨ ¬ v 379 ∨ v 373 ∨ ¬ v 137 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b411 : v 411 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b380 : v 380 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b375 : ¬ v 375 := u4x2 h.g40.c3561 (neg2 b69) (neg2 b137) (neg2 b411)
  have b374 : ¬ v 374 := u4x2 h.g40.c3560 (neg2 b69) (neg2 b137) (neg2 b411)
  have b12 : v 12 := u3x2 h.g24.c2170 (neg2 b411) (neg2 b380)
  have b11 : v 11 := u5x0 (d10303 v h) (neg2 b380) b374 b375 b373
  have b9 : v 9 := u5x0 (d10306 v h) (neg2 b379) b374 b375 b373
  exact u4x4 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b10) (neg2 b12)

theorem d14921 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 4 ∨ ¬ v 444 ∨ ¬ v 36 ∨ v 8 ∨ ¬ v 21 ∨ v 25 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b63 : ¬ v 63 := u12x0 (d14919 v h) b4 (neg2 b444) (neg2 b36) b8 (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b10 : v 10 := u9x1 (d14484 v h) b63 b4 (neg2 b62) b544 b507 b8 (neg2 b85) b60
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b579 : ¬ v 579 := u2x0 (d8417 v h) b25
  have b330 : ¬ v 330 := u2x0 h.g19.c1710 (neg2 b62)
  have b282 : ¬ v 282 := u2x0 h.g15.c1338 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  have b64 : ¬ v 64 := u5x0 (d14913 v h) (neg2 b29) (neg2 b444) (neg2 b21) (neg2 b476)
  have b6 : ¬ v 6 := u4x0 h.g2.c211 (neg2 b10) (neg2 b27) (neg2 b29)
  have b580 : ¬ v 580 := u3x0 h.g35.c3102 (neg2 b62) b28
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b380 : v 380 := u2x0 h.g30.c2653 b64
  have b540 : ¬ v 540 := u2x0 h.g31.c2677 b64
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b411 : ¬ v 411 := u7x0 (d14920 v h) (neg2 b380) (neg2 b10) (neg2 b379) b373 (neg2 b137) (neg2 b69)
  have b378 : v 378 := u15x1 (d14910 v h) b411 b6 (neg2 b29) b4 (neg2 b27) (neg2 b444) (neg2 b36) (neg2 b21) b25 (neg2 b20) (neg2 b62) b33 b18 (neg2 b69)
  have b35 : ¬ v 35 := u13x0 (d14917 v h) (neg2 b378) b6 (neg2 b29) b4 (neg2 b27) (neg2 b36) b8 (neg2 b21) (neg2 b20) (neg2 b62) b18 (neg2 b69)
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b26 : ¬ v 26 := u18x0 (d14918 v h) b35 (neg2 b378) b612 b540 (neg2 b29) b4 (neg2 b27) (neg2 b444) (neg2 b36) b8 (neg2 b21) b59 (neg2 b20) (neg2 b62) b33 b138 (neg2 b69)
  have b94 : ¬ v 94 := u12x1 (d14900 v h) b26 b411 b576 b580 (neg2 b29) b4 b544 (neg2 b21) b579 b18 (neg2 b69)
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b78 : ¬ v 78 := u9x1 (d14246 v h) (neg2 b101) b26 b4 (neg2 b85) b333 b285 b330 b282
  exact u10x10 (d13384 v h) b99 b78 b18 b26 (neg2 b21) b148 (neg2 b29) b153 (neg2 b74) (neg2 b73)

theorem d14922 (v : Nat → Prop) (h : Inputs v) : v 378 ∨ ¬ v 381 ∨ ¬ v 14 ∨ v 328 ∨ v 280 ∨ ¬ v 10 ∨ ¬ v 379 ∨ v 373 ∨ ¬ v 62 ∨ v 138 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : ¬ v 378 := fun z => rejected (Or.inl z)
  have b381 : v 381 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b324 : ¬ v 324 := u2x0 h.g19.c1665 (neg2 b62)
  have b276 : ¬ v 276 := u2x0 h.g14.c1293 (neg2 b62)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b277 : ¬ v 277 := u2x0 h.g15.c1304 b82
  have b325 : ¬ v 325 := u2x0 h.g19.c1676 b83
  have b275 : ¬ v 275 := u8x0 (d12104 v h) (neg2 b2) (neg2 b137) b279 (neg2 b69) b280 b276 b277
  have b323 : ¬ v 323 := u7x0 (d12103 v h) (neg2 b137) b327 (neg2 b69) b328 b324 b325
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b9 : v 9 := u5x0 (d10306 v h) (neg2 b379) b374 b375 b373
  have b13 : v 13 := u5x0 (d10302 v h) (neg2 b381) b374 b375 b373
  exact u4x4 h.g0.c24 (neg2 b9) (neg2 b13) (neg2 b10) (neg2 b14)

theorem d14923 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ v 9 ∨ v 352 ∨ v 304 ∨ v 303 ∨ v 351 ∨ v 508 ∨ ¬ v 62 ∨ v 507 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inl z))
  have b352 : ¬ v 352 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b304 : ¬ v 304 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b303 : ¬ v 303 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b348 : ¬ v 348 := u2x0 h.g21.c1845 (neg2 b62)
  have b300 : ¬ v 300 := u2x0 h.g17.c1473 (neg2 b62)
  have b349 : ¬ v 349 := u3x0 h.g21.c1858 (neg2 b58) b9
  have b301 : ¬ v 301 := u3x0 h.g17.c1486 (neg2 b58) b9
  have b347 : ¬ v 347 := u7x3 (d10092 v h) b9 (neg2 b84) b352 b349 b351 b348
  have b299 : ¬ v 299 := u7x2 (d10036 v h) b9 (neg2 b84) b301 b300 b303 b304
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  exact u2x2 h.g29.c2560 (neg2 b509) b299

theorem d14924 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 35 ∨ ¬ v 208 ∨ ¬ v 36 ∨ ¬ v 173 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b5 : v 5 := u3x2 h.g10.c906 (neg2 b173) (neg2 b91)
  have b7 : v 7 := u3x2 h.g12.c1044 (neg2 b208) (neg2 b91)
  exact u4x4 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b35) (neg2 b36)

theorem d14925 (v : Nat → Prop) (h : Inputs v) : v 9 ∨ v 91 ∨ ¬ v 35 ∨ v 352 ∨ v 304 ∨ v 303 ∨ v 351 ∨ v 243 ∨ v 508 ∨ ¬ v 27 ∨ ¬ v 61 ∨ v 25 ∨ ¬ v 62 ∨ v 33 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : ¬ v 9 := fun z => rejected (Or.inl z)
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b352 : ¬ v 352 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b304 : ¬ v 304 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b303 : ¬ v 303 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b98 : ¬ v 98 := u5x0 (d10004 v h) b9 b243 b242 b241
  have b58 : ¬ v 58 := u10x0 (d14923 v h) b9 b352 b304 b303 b351 b508 (neg2 b62) b507 (neg2 b84)
  exact u8x8 (d14397 v h) b98 b58 (neg2 b35) b91 (neg2 b27) (neg2 b61) b33 b25

theorem d14926 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 14 ∨ v 214 ∨ ¬ v 10 ∨ ¬ v 21 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 212 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b13 : ¬ v 13 := u4x1 h.g0.c24 (neg2 b9) (neg2 b10) (neg2 b14)
  have b213 : v 213 := u6x3 (d9856 v h) b80 (neg2 b57) b7 b212 b214
  exact u2x2 h.g12.c1066 (neg2 b213) b13

theorem d14927 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 444 ∨ ¬ v 36 ∨ v 8 ∨ ¬ v 21 ∨ v 25 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b579 : ¬ v 579 := u2x0 (d8417 v h) b25
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b63 : ¬ v 63 := u12x0 (d14919 v h) b4 (neg2 b444) (neg2 b36) b8 (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b10 : v 10 := u9x1 (d14484 v h) b63 b4 (neg2 b62) b544 b507 b8 (neg2 b85) b60
  have b29 : ¬ v 29 := u12x0 (d14921 v h) b4 (neg2 b444) (neg2 b36) b8 (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b208 : v 208 := u3x0 (d14252 v h) b29 (neg2 b69)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b351 : ¬ v 351 := u3x0 h.g21.c1875 (neg2 b94) b29
  have b303 : ¬ v 303 := u3x0 h.g17.c1503 (neg2 b94) b29
  have b101 : ¬ v 101 := u4x1 (d14810 v h) b29 (neg2 b94) b242
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b218 : v 218 := u6x2 (d9860 v h) b80 (neg2 b72) b219 b8 b217
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b23 : ¬ v 23 := u4x3 h.g2.c192 (neg2 b10) (neg2 b14) (neg2 b21)
  have b65 : ¬ v 65 := u3x1 h.g26.c2306 (neg2 b444) b23
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b378 : v 378 := u11x0 (d14922 v h) (neg2 b381) (neg2 b14) b328 b280 (neg2 b10) (neg2 b379) b373 (neg2 b62) b138 (neg2 b69)
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b9 : ¬ v 9 := u8x0 (d14926 v h) (neg2 b14) b214 (neg2 b10) (neg2 b21) (neg2 b20) (neg2 b476) b212
  have b98 : ¬ v 98 := u5x0 (d10004 v h) b9 b243 b242 b241
  have b58 : ¬ v 58 := u10x0 (d14923 v h) b9 b352 b304 b303 b351 b508 (neg2 b62) b507 (neg2 b84)
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  have b123 : v 123 := u6x4 (d9796 v h) b58 (neg2 b75) b124 b33 b122
  have b91 : v 91 := u2x1 h.g8.c692 (neg2 b123)
  have b7 : v 7 := u3x2 h.g12.c1044 (neg2 b208) (neg2 b91)
  have b35 : ¬ v 35 := u5x1 (d14924 v h) (neg2 b91) (neg2 b208) (neg2 b36) (neg2 b173)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b509 : v 509 := u12x2 (d12964 v h) (neg2 b378) b507 b612 b508 b34 b8 (neg2 b62) b544 b4 (neg2 b85) (neg2 b102)
  have b347 : v 347 := u9x2 (d13822 v h) b508 b612 b37 b34 (neg2 b102) b411 b507 b60
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b582 : ¬ v 582 := u3x0 h.g35.c3119 (neg2 b347) b29
  exact u6x6 (d10214 v h) (neg2 b299) b29 b582 b579 (neg2 b94) b580

theorem d14928 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 378 ∨ ¬ v 35 ∨ ¬ v 29 ∨ ¬ v 4 ∨ ¬ v 27 ∨ ¬ v 444 ∨ ¬ v 21 ∨ v 25 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b6 : ¬ v 6 := u4x1 h.g2.c232 (neg2 b4) (neg2 b34) (neg2 b35)
  have b26 : ¬ v 26 := u4x0 h.g5.c428 (neg2 b27) (neg2 b34) (neg2 b35)
  have b5 : ¬ v 5 := u4x1 h.g1.c92 (neg2 b2) (neg2 b34) (neg2 b35)
  exact u14x14 (d14430 v h) b378 b26 (neg2 b4) (neg2 b35) (neg2 b29) (neg2 b21) b5 b18 (neg2 b27) (neg2 b444) b33 b25 b6 (neg2 b69)

theorem d14929 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ v 34 ∨ v 378 ∨ ¬ v 35 ∨ ¬ v 29 ∨ ¬ v 27 ∨ ¬ v 61 ∨ ¬ v 36 ∨ v 8 ∨ ¬ v 21 ∨ v 25 ∨ ¬ v 20 ∨ v 33 ∨ v 18 ∨ ¬ v 173 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b91 : ¬ v 91 := u5x0 (d14924 v h) (neg2 b35) (neg2 b208) (neg2 b36) (neg2 b173)
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  exact u15x15 (d14433 v h) b378 b34 (neg2 b35) (neg2 b36) (neg2 b29) (neg2 b21) b91 b18 (neg2 b27) (neg2 b61) b33 (neg2 b20) b25 b158 b148

theorem d14930 (v : Nat → Prop) (h : Inputs v) : v 378 ∨ ¬ v 35 ∨ v 10 ∨ ¬ v 29 ∨ ¬ v 444 ∨ ¬ v 36 ∨ v 8 ∨ ¬ v 21 ∨ v 25 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : ¬ v 378 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b608 : ¬ v 608 := u3x0 h.g38.c3399 (neg2 b62) b28
  have b4 : v 4 := u11x0 (d14927 v h) (neg2 b444) (neg2 b36) b8 (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b78 : ¬ v 78 := u2x1 h.g27.c2403 b378
  have b81 : ¬ v 81 := u2x1 h.g27.c2406 b378
  have b34 : ¬ v 34 := u12x0 (d14928 v h) b378 (neg2 b35) (neg2 b29) (neg2 b4) (neg2 b27) (neg2 b444) (neg2 b21) b25 b33 b18 (neg2 b69)
  have b208 : ¬ v 208 := u15x0 (d14929 v h) b34 b378 (neg2 b35) (neg2 b29) (neg2 b27) (neg2 b61) (neg2 b36) b8 (neg2 b21) b25 (neg2 b20) b33 b18 (neg2 b173)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b92 : v 92 := u14x12 (d14611 v h) b99 b78 (neg2 b75) (neg2 b74) (neg2 b73) (neg2 b35) (neg2 b29) (neg2 b36) (neg2 b27) (neg2 b21) b18 (neg2 b20) b148
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b5 : ¬ v 5 := u4x1 h.g0.c8 (neg2 b2) (neg2 b4) (neg2 b6)
  exact u19x19 (d14245 v h) b208 b10 b81 b608 b576 (neg2 b27) (neg2 b61) (neg2 b102) (neg2 b35) b8 (neg2 b3) b217 b575 b80 (neg2 b62) b33 b5 (neg2 b6) (neg2 b69)

theorem d14931 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 91 ∨ ¬ v 94 ∨ ¬ v 35 ∨ v 10 ∨ v 576 ∨ v 580 ∨ v 540 ∨ ¬ v 4 ∨ ¬ v 61 ∨ v 8 ∨ v 25 ∨ ¬ v 476 ∨ v 33 ∨ v 138 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inl z))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b65 : ¬ v 65 := u5x0 (d14191 v h) (neg2 b27) (neg2 b508) (neg2 b35) (neg2 b476)
  have b14 : v 14 := u15x0 (d14461 v h) b279 b91 b327 (neg2 b35) b81 b10 b1 (neg2 b476) (neg2 b61) b33 b8 b25 (neg2 b85) (neg2 b84)
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  have b13 : ¬ v 13 := u4x1 h.g0.c12 (neg2 b2) (neg2 b4) (neg2 b14)
  have b275 : ¬ v 275 := u8x0 (d7638 v h) b580 b540 (neg2 b84) b25 b13 (neg2 b94) b1
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : v 375 := u5x3 (d10302 v h) b13 (neg2 b381) b374 b373
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b542 : ¬ v 542 := u3x0 h.g31.c2695 (neg2 b323) b1
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  exact u6x6 (d10131 v h) b13 (neg2 b311) b542 b540 b539 (neg2 b84)

theorem d14932 (v : Nat → Prop) (h : Inputs v) : v 9 ∨ ¬ v 243 ∨ v 508 ∨ ¬ v 35 ∨ ¬ v 63 ∨ v 1 ∨ ¬ v 27 ∨ ¬ v 61 ∨ v 37 ∨ v 25 ∨ ¬ v 62 ∨ v 33 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : ¬ v 9 := fun z => rejected (Or.inl z)
  have b243 : v 243 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b58 : v 58 := u13x4 (d14911 v h) (neg2 b243) b9 (neg2 b35) b508 (neg2 b63) (neg2 b27) (neg2 b61) b37 b25 (neg2 b62) b33 (neg2 b69)
  exact u6x6 (d14030 v h) (neg2 b58) b9 b1 b508 b33 (neg2 b84)

theorem d14934 (v : Nat → Prop) (h : Inputs v) : v 9 ∨ v 508 ∨ v 118 ∨ v 92 ∨ ¬ v 35 ∨ v 10 ∨ v 540 ∨ ¬ v 29 ∨ ¬ v 63 ∨ v 1 ∨ ¬ v 27 ∨ ¬ v 61 ∨ v 37 ∨ ¬ v 21 ∨ v 373 ∨ v 25 ∨ ¬ v 62 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : ¬ v 9 := fun z => rejected (Or.inl z)
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inl z))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b379 : ¬ v 379 := u8x2 (d12961 v h) b33 b9 b508 b540 b373 b1 (neg2 b84)
  have b58 : ¬ v 58 := u6x0 (d14030 v h) b9 b1 b508 b33 (neg2 b84)
  have b243 : ¬ v 243 := u13x1 (d14932 v h) b9 b508 (neg2 b35) (neg2 b63) b1 (neg2 b27) (neg2 b61) b37 b25 (neg2 b62) b33 (neg2 b69)
  have b78 : ¬ v 78 := u2x1 h.g29.c2529 b379
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  exact u12x12 (d14447 v h) b78 b58 b99 b243 (neg2 b29) (neg2 b21) b118 b18 (neg2 b61) b25 b92 (neg2 b69)

theorem d14935 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ ¬ v 35 ∨ v 10 ∨ ¬ v 63 ∨ ¬ v 444 ∨ ¬ v 36 ∨ v 8 ∨ ¬ v 21 ∨ v 25 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b29 : v 29 := u3x2 h.g27.c2430 (neg2 b476) (neg2 b63)
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b580 : ¬ v 580 := u3x0 h.g35.c3102 (neg2 b62) b28
  have b540 : ¬ v 540 := u5x0 (d14227 v h) (neg2 b63) (neg2 b21) (neg2 b20) (neg2 b62)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b4 : v 4 := u11x0 (d14927 v h) (neg2 b444) (neg2 b36) b8 (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b70 : ¬ v 70 := u2x0 (d9094 v h) b17
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b91 : ¬ v 91 := u5x0 (d14924 v h) (neg2 b35) (neg2 b208) (neg2 b36) (neg2 b173)
  have b118 : ¬ v 118 := u2x0 h.g8.c679 (neg2 b94)
  have b508 : ¬ v 508 := u16x0 (d14931 v h) b91 (neg2 b94) (neg2 b35) b10 b576 b580 b540 (neg2 b4) (neg2 b61) b8 b25 (neg2 b476) b33 b138 (neg2 b69)
  have b9 : v 9 := u20x0 (d14934 v h) b508 b118 b92 (neg2 b35) b10 b540 (neg2 b29) (neg2 b63) b1 (neg2 b27) (neg2 b61) b37 (neg2 b21) b373 b25 (neg2 b62) b33 b18 (neg2 b69)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b101 : v 101 := u8x0 (d14808 v h) b7 (neg2 b4) b8 (neg2 b476) b217 (neg2 b2) b212
  have b280 : ¬ v 280 := u3x0 h.g15.c1330 (neg2 b101) b25
  have b328 : ¬ v 328 := u3x0 h.g19.c1702 (neg2 b101) b25
  have b58 : ¬ v 58 := u8x2 (d14259 v h) (neg2 b101) b1 b25 b327 b279 (neg2 b62) (neg2 b84)
  have b81 : ¬ v 81 := u10x2 (d10540 v h) b7 b280 (neg2 b62) b1 b70 b328 b279 b33 b327
  have b98 : v 98 := u8x0 (d14397 v h) b58 (neg2 b35) b91 (neg2 b27) (neg2 b61) b33 b25
  have b14 : v 14 := u15x0 (d14461 v h) b279 b91 b327 (neg2 b35) b81 b10 b1 (neg2 b476) (neg2 b61) b33 b8 b25 (neg2 b85) (neg2 b84)
  have b214 : ¬ v 214 := u2x0 h.g12.c1068 (neg2 b98)
  have b13 : ¬ v 13 := u4x1 h.g0.c12 (neg2 b2) (neg2 b4) (neg2 b14)
  have b213 : v 213 := u6x3 (d9856 v h) b80 (neg2 b57) b7 b212 b214
  exact u2x2 h.g12.c1066 (neg2 b213) b13

theorem d14936 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ v 10 ∨ ¬ v 63 ∨ ¬ v 444 ∨ ¬ v 36 ∨ v 8 ∨ ¬ v 21 ∨ v 25 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b29 : v 29 := u3x2 h.g27.c2430 (neg2 b476) (neg2 b63)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b4 : v 4 := u11x0 (d14927 v h) (neg2 b444) (neg2 b36) b8 (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b378 : v 378 := u14x0 (d14930 v h) (neg2 b35) b10 (neg2 b29) (neg2 b444) (neg2 b36) b8 (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b208 : ¬ v 208 := u14x0 (d14935 v h) (neg2 b35) b10 (neg2 b63) (neg2 b444) (neg2 b36) b8 (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b58 : ¬ v 58 := u8x2 (d14259 v h) (neg2 b101) b1 b25 b327 b279 (neg2 b62) (neg2 b84)
  have b159 : ¬ v 159 := u2x0 h.g9.c833 b99
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b91 : v 91 := u10x9 (d14242 v h) b58 b119 b25 (neg2 b27) b124 (neg2 b35) (neg2 b75) (neg2 b74) b33
  have b5 : v 5 := u3x2 h.g10.c906 (neg2 b173) (neg2 b91)
  have b6 : ¬ v 6 := u4x3 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b4)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b7 : ¬ v 7 := u4x1 h.g1.c98 (neg2 b5) (neg2 b35) (neg2 b36)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b78 : v 78 := u9x0 (d14553 v h) (neg2 b35) b26 b34 b154 b159 (neg2 b27) (neg2 b62) b92
  have b379 : ¬ v 379 := u10x0 (d14595 v h) (neg2 b378) (neg2 b63) b9 b37 (neg2 b21) b7 b59 b33 (neg2 b20)
  exact u2x2 h.g29.c2529 b379 (neg2 b78)

theorem d14938 (v : Nat → Prop) (h : Inputs v) : v 378 ∨ v 149 ∨ v 328 ∨ v 280 ∨ v 253 ∨ v 248 ∨ v 10 ∨ ¬ v 380 ∨ ¬ v 4 ∨ ¬ v 21 ∨ v 59 ∨ ¬ v 62 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : ¬ v 378 := fun z => rejected (Or.inl z)
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inl z))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b248 : ¬ v 248 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b380 : v 380 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b324 : ¬ v 324 := u2x0 h.g19.c1665 (neg2 b62)
  have b276 : ¬ v 276 := u2x0 h.g14.c1293 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b78 : ¬ v 78 := u2x1 h.g27.c2403 b378
  have b81 : ¬ v 81 := u2x1 h.g27.c2406 b378
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b277 : ¬ v 277 := u2x0 h.g15.c1304 b82
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b325 : ¬ v 325 := u2x0 h.g19.c1676 b83
  have b275 : ¬ v 275 := u8x0 (d12104 v h) (neg2 b2) (neg2 b137) b279 (neg2 b69) b280 b276 b277
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b323 : ¬ v 323 := u7x0 (d12103 v h) (neg2 b137) b327 (neg2 b69) b328 b324 b325
  have b401 : ¬ v 401 := u2x0 h.g24.c2120 b275
  have b15 : ¬ v 15 := u4x1 h.g0.c13 (neg2 b2) (neg2 b4) (neg2 b16)
  have b402 : ¬ v 402 := u2x0 h.g24.c2123 b323
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b11 : v 11 := u5x2 (d9722 v h) b59 (neg2 b380) b401 b402
  have b9 : v 9 := u6x4 (d9880 v h) b81 (neg2 b57) b248 b249 b247
  exact u4x4 h.g0.c51 (neg2 b9) (neg2 b11) (neg2 b21) (neg2 b22)

theorem d14939 (v : Nat → Prop) (h : Inputs v) : v 123 ∨ v 411 ∨ ¬ v 378 ∨ v 58 ∨ v 149 ∨ ¬ v 102 ∨ ¬ v 39 ∨ v 508 ∨ v 10 ∨ v 612 ∨ ¬ v 444 ∨ ¬ v 36 ∨ ¬ v 21 ∨ v 59 ∨ ¬ v 20 ∨ ¬ v 62 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b123 : ¬ v 123 := fun z => rejected (Or.inl z)
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b38 : ¬ v 38 := u20x11 (d14278 v h) (neg2 b36) b411 (neg2 b378) b149 b10 (neg2 b21) (neg2 b39) b508 b612 (neg2 b444) b59 (neg2 b102) b18 (neg2 b20) (neg2 b75) (neg2 b73) b33 b123 (neg2 b69)
  exact u2x2 h.g8.c691 (neg2 b122) b38

theorem d14940 (v : Nat → Prop) (h : Inputs v) : v 10 ∨ ¬ v 63 ∨ ¬ v 444 ∨ ¬ v 36 ∨ v 8 ∨ ¬ v 21 ∨ v 25 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : ¬ v 10 := fun z => rejected (Or.inl z)
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b29 : v 29 := u3x2 h.g27.c2430 (neg2 b476) (neg2 b63)
  have b64 : ¬ v 64 := u5x0 (d14913 v h) (neg2 b29) (neg2 b444) (neg2 b21) (neg2 b476)
  have b380 : v 380 := u2x0 h.g30.c2653 b64
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b612 : ¬ v 612 := u3x0 h.g39.c3441 (neg2 b63) b37
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b540 : ¬ v 540 := u5x0 (d14227 v h) (neg2 b63) (neg2 b21) (neg2 b20) (neg2 b62)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b4 : v 4 := u11x0 (d14927 v h) (neg2 b444) (neg2 b36) b8 (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b35 : ¬ v 35 := u13x0 (d14936 v h) b10 (neg2 b63) (neg2 b444) (neg2 b36) b8 (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b193 : v 193 := u5x1 (d8224 v h) b35 b172 b192 (neg2 b444)
  have b508 : ¬ v 508 := u3x0 h.g29.c2555 (neg2 b61) b35
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b58 : ¬ v 58 := u8x1 (d14220 v h) b1 b328 b280 b279 b327 (neg2 b62) (neg2 b84)
  have b378 : v 378 := u14x0 (d14938 v h) b149 b328 b280 b253 b248 b10 (neg2 b380) (neg2 b4) (neg2 b21) b59 (neg2 b62) b18 (neg2 b69)
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b123 : v 123 := u19x0 (d14939 v h) b411 (neg2 b378) b58 b149 (neg2 b102) (neg2 b39) b508 b10 b612 (neg2 b444) (neg2 b36) (neg2 b21) b59 (neg2 b20) (neg2 b62) b33 b18 (neg2 b69)
  have b91 : v 91 := u2x1 h.g8.c692 (neg2 b123)
  have b5 : v 5 := u3x2 h.g10.c906 (neg2 b173) (neg2 b91)
  have b6 : ¬ v 6 := u4x3 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b4)
  have b92 : v 92 := u16x14 (d14465 v h) b508 b540 (neg2 b63) b10 (neg2 b21) (neg2 b5) b18 b411 b1 (neg2 b476) (neg2 b61) b33 b8 b25 (neg2 b69)
  exact u3x3 h.g10.c907 (neg2 b173) (neg2 b92) b6

theorem d14941 (v : Nat → Prop) (h : Inputs v) : v 378 ∨ ¬ v 35 ∨ v 6 ∨ v 26 ∨ ¬ v 29 ∨ ¬ v 4 ∨ ¬ v 27 ∨ ¬ v 444 ∨ ¬ v 36 ∨ v 8 ∨ ¬ v 21 ∨ v 25 ∨ ¬ v 20 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : ¬ v 378 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b34 : ¬ v 34 := u12x0 (d14928 v h) b378 (neg2 b35) (neg2 b29) (neg2 b4) (neg2 b27) (neg2 b444) (neg2 b21) b25 b33 b18 (neg2 b69)
  have b5 : v 5 := u14x6 (d14430 v h) b378 b26 (neg2 b4) (neg2 b35) (neg2 b29) (neg2 b21) b18 (neg2 b27) (neg2 b444) b33 b25 b6 (neg2 b69)
  have b7 : v 7 := u17x1 (d14457 v h) b378 b34 (neg2 b35) (neg2 b36) (neg2 b29) (neg2 b21) b26 b18 (neg2 b27) (neg2 b61) b33 b8 (neg2 b20) b25 b92 (neg2 b69)
  exact u4x4 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b35) (neg2 b36)

theorem d14942 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 81 ∨ v 118 ∨ v 91 ∨ ¬ v 35 ∨ v 6 ∨ v 9 ∨ ¬ v 29 ∨ ¬ v 4 ∨ v 79 ∨ ¬ v 61 ∨ v 8 ∨ ¬ v 21 ∨ v 25 ∨ ¬ v 476 ∨ v 33 ∨ v 138 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : ¬ v 58 := fun z => rejected (Or.inl z)
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inl z))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b98 : v 98 := u8x0 (d14397 v h) b58 (neg2 b35) b91 (neg2 b27) (neg2 b61) b33 b25
  have b249 : ¬ v 249 := u2x0 h.g13.c1206 (neg2 b98)
  have b248 : v 248 := u6x2 (d9880 v h) b81 (neg2 b57) b249 b9 b247
  have b13 : v 13 := u2x1 h.g13.c1204 (neg2 b248)
  have b14 : ¬ v 14 := u4x3 h.g0.c12 (neg2 b2) (neg2 b13) (neg2 b4)
  have b183 : ¬ v 183 := u2x0 h.g11.c942 b14
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b184 : v 184 := u6x2 (d9836 v h) b79 (neg2 b72) b183 b182 b6
  have b219 : v 219 := u6x3 (d9860 v h) b80 (neg2 b72) b218 b8 b217
  have b100 : v 100 := u2x1 h.g11.c943 (neg2 b184)
  have b101 : v 101 := u2x1 h.g12.c1081 (neg2 b219)
  have b114 : ¬ v 114 := u2x0 h.g7.c668 (neg2 b100)
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b117 : v 117 := u6x3 (d9793 v h) b58 (neg2 b74) b119 b25 b118
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b30 : v 30 := u2x1 h.g7.c677 (neg2 b117)
  exact u4x4 h.g4.c331 (neg2 b21) (neg2 b22) (neg2 b29) (neg2 b30)

theorem d14943 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 94 ∨ ¬ v 378 ∨ ¬ v 35 ∨ v 6 ∨ v 576 ∨ v 580 ∨ v 540 ∨ ¬ v 4 ∨ ¬ v 36 ∨ v 8 ∨ v 25 ∨ ¬ v 476 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b101 : ¬ v 101 := u8x0 (d14259 v h) b1 (neg2 b58) b25 b327 b279 (neg2 b62) (neg2 b84)
  have b281 : v 281 := u8x0 (d14895 v h) (neg2 b377) (neg2 b35) (neg2 b378) b6 (neg2 b36) b8 b60
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b578 : v 578 := u6x3 (d10200 v h) (neg2 b281) b18 b576 b575 (neg2 b93)
  have b218 : v 218 := u6x2 (d9860 v h) b80 (neg2 b72) b219 b8 b217
  have b323 : ¬ v 323 := u3x1 h.g35.c3074 (neg2 b578) b17
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b13 : ¬ v 13 := u4x1 h.g0.c12 (neg2 b2) (neg2 b4) (neg2 b14)
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b275 : ¬ v 275 := u8x0 (d7638 v h) b580 b540 (neg2 b84) b25 b13 (neg2 b94) b1
  exact u2x2 h.g23.c2056 (neg2 b374) b275

theorem d14944 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ ¬ v 378 ∨ ¬ v 35 ∨ v 6 ∨ v 9 ∨ v 580 ∨ v 540 ∨ ¬ v 63 ∨ ¬ v 4 ∨ v 79 ∨ ¬ v 61 ∨ v 37 ∨ ¬ v 36 ∨ v 8 ∨ ¬ v 21 ∨ v 25 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b29 : v 29 := u3x2 h.g27.c2430 (neg2 b476) (neg2 b63)
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b91 : ¬ v 91 := u5x0 (d14924 v h) (neg2 b35) (neg2 b208) (neg2 b36) (neg2 b173)
  have b118 : ¬ v 118 := u2x0 h.g8.c679 (neg2 b94)
  have b58 : ¬ v 58 := u15x0 (d14943 v h) (neg2 b94) (neg2 b378) (neg2 b35) b6 b576 b580 b540 (neg2 b4) (neg2 b36) b8 b25 (neg2 b476) b18 (neg2 b69)
  have b98 : v 98 := u8x0 (d14397 v h) b58 (neg2 b35) b91 (neg2 b27) (neg2 b61) b33 b25
  have b81 : v 81 := u18x1 (d14942 v h) b58 b118 b91 (neg2 b35) b6 b9 (neg2 b29) (neg2 b4) b79 (neg2 b61) b8 (neg2 b21) b25 (neg2 b476) b33 b138 (neg2 b69)
  have b243 : v 243 := u5x2 (d10004 v h) (neg2 b98) b9 b242 b241
  have b508 : ¬ v 508 := u2x0 h.g29.c2552 (neg2 b81)
  exact u13x13 (d14932 v h) b9 (neg2 b243) b508 (neg2 b35) (neg2 b63) b1 (neg2 b27) (neg2 b61) b37 b25 (neg2 b62) b33 (neg2 b69)

theorem d14945 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 63 ∨ ¬ v 444 ∨ ¬ v 36 ∨ v 8 ∨ ¬ v 21 ∨ v 25 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b29 : v 29 := u3x2 h.g27.c2430 (neg2 b476) (neg2 b63)
  have b10 : v 10 := u12x0 (d14940 v h) (neg2 b63) (neg2 b444) (neg2 b36) b8 (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b6 : ¬ v 6 := u4x0 h.g2.c211 (neg2 b10) (neg2 b27) (neg2 b29)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b4 : v 4 := u11x0 (d14927 v h) (neg2 b444) (neg2 b36) b8 (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b9 : ¬ v 9 := u4x1 h.g0.c10 (neg2 b2) (neg2 b4) (neg2 b10)
  have b26 : ¬ v 26 := u4x2 h.g2.c206 (neg2 b4) (neg2 b10) (neg2 b29)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b580 : ¬ v 580 := u3x0 h.g35.c3102 (neg2 b62) b28
  have b540 : ¬ v 540 := u5x0 (d14227 v h) (neg2 b63) (neg2 b21) (neg2 b20) (neg2 b62)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b378 : v 378 := u16x0 (d14941 v h) (neg2 b35) b6 b26 (neg2 b29) (neg2 b4) (neg2 b27) (neg2 b444) (neg2 b36) b8 (neg2 b21) b25 (neg2 b20) b33 b18 (neg2 b69)
  have b208 : ¬ v 208 := u20x0 (d14944 v h) (neg2 b378) (neg2 b35) b6 b9 b580 b540 (neg2 b63) (neg2 b4) b79 (neg2 b61) b37 (neg2 b36) b8 (neg2 b21) b25 (neg2 b476) b33 b18 (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b98 : ¬ v 98 := u5x0 (d10004 v h) b9 b243 b242 b241
  have b58 : ¬ v 58 := u8x2 (d14259 v h) (neg2 b101) b1 b25 b327 b279 (neg2 b62) (neg2 b84)
  have b78 : v 78 := u10x1 (d13384 v h) b99 b18 b26 (neg2 b21) b148 (neg2 b29) b153 (neg2 b74) (neg2 b73)
  have b91 : v 91 := u8x3 (d14397 v h) b98 b58 (neg2 b35) (neg2 b27) (neg2 b61) b33 b25
  have b379 : v 379 := u2x0 h.g29.c2529 (neg2 b78)
  have b5 : v 5 := u3x2 h.g10.c906 (neg2 b173) (neg2 b91)
  have b7 : v 7 := u10x6 (d14595 v h) (neg2 b379) (neg2 b378) (neg2 b63) b9 b37 (neg2 b21) b59 b33 (neg2 b20)
  exact u4x4 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b35) (neg2 b36)

theorem d14946 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ ¬ v 444 ∨ ¬ v 36 ∨ v 8 ∨ ¬ v 21 ∨ v 25 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b4 : v 4 := u11x0 (d14927 v h) (neg2 b444) (neg2 b36) b8 (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b324 : ¬ v 324 := u2x0 h.g19.c1665 (neg2 b62)
  have b276 : ¬ v 276 := u2x0 h.g14.c1293 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b29 : v 29 := u3x2 h.g27.c2430 (neg2 b476) (neg2 b63)
  have b540 : ¬ v 540 := u5x0 (d14227 v h) (neg2 b63) (neg2 b21) (neg2 b20) (neg2 b62)
  have b10 : v 10 := u12x0 (d14940 v h) (neg2 b63) (neg2 b444) (neg2 b36) b8 (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b26 : ¬ v 26 := u4x2 h.g2.c206 (neg2 b4) (neg2 b10) (neg2 b29)
  have b9 : ¬ v 9 := u4x1 h.g0.c10 (neg2 b2) (neg2 b4) (neg2 b10)
  have b6 : ¬ v 6 := u4x0 h.g2.c211 (neg2 b10) (neg2 b27) (neg2 b29)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b35 : ¬ v 35 := u12x0 (d14945 v h) (neg2 b63) (neg2 b444) (neg2 b36) b8 (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b193 : v 193 := u5x1 (d8224 v h) b35 b172 b192 (neg2 b444)
  have b508 : ¬ v 508 := u3x0 h.g29.c2555 (neg2 b61) b35
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b379 : ¬ v 379 := u8x2 (d12961 v h) b33 b9 b508 b540 b373 b1 (neg2 b84)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b23 : ¬ v 23 := u4x1 h.g4.c357 (neg2 b20) (neg2 b36) (neg2 b39)
  have b82 : ¬ v 82 := u2x1 h.g29.c2533 b379
  have b78 : ¬ v 78 := u2x1 h.g29.c2529 b379
  have b83 : ¬ v 83 := u2x1 h.g29.c2534 b379
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b65 : ¬ v 65 := u3x1 h.g26.c2306 (neg2 b444) b23
  have b277 : ¬ v 277 := u2x0 h.g15.c1304 b82
  have b99 : v 99 := u10x0 (d13384 v h) b78 b18 b26 (neg2 b21) b148 (neg2 b29) b153 (neg2 b74) (neg2 b73)
  have b325 : ¬ v 325 := u2x0 h.g19.c1676 b83
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  have b275 : ¬ v 275 := u8x0 (d12104 v h) (neg2 b2) (neg2 b137) b279 (neg2 b69) b280 b276 b277
  have b184 : ¬ v 184 := u2x0 h.g11.c944 (neg2 b99)
  have b323 : ¬ v 323 := u7x0 (d12103 v h) (neg2 b137) b327 (neg2 b69) b328 b324 b325
  have b405 : ¬ v 405 := u2x0 h.g24.c2131 b275
  have b183 : v 183 := u6x3 (d9836 v h) b79 (neg2 b72) b184 b182 b6
  have b406 : ¬ v 406 := u2x0 h.g24.c2134 b323
  have b13 : v 13 := u5x4 (d9724 v h) b59 (neg2 b381) b406 b405
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  exact u4x4 h.g0.c12 (neg2 b2) (neg2 b13) (neg2 b4) (neg2 b14)

theorem d14947 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 35 ∨ v 63 ∨ ¬ v 4 ∨ ¬ v 444 ∨ v 8 ∨ ¬ v 21 ∨ v 25 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 138 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b70 : ¬ v 70 := u2x0 (d9094 v h) b17
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b64 : ¬ v 64 := u5x0 (d14913 v h) (neg2 b29) (neg2 b444) (neg2 b21) (neg2 b476)
  have b5 : ¬ v 5 := u10x3 (d14467 v h) (neg2 b29) b63 (neg2 b21) b1 b373 (neg2 b476) (neg2 b444) b33 (neg2 b84)
  have b540 : ¬ v 540 := u2x0 h.g31.c2677 b64
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b9 : v 9 := u7x2 (d13534 v h) b63 b33 b540 b373 b1 (neg2 b84)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b10 : ¬ v 10 := u4x3 h.g0.c10 (neg2 b2) (neg2 b9) (neg2 b4)
  have b101 : v 101 := u8x0 (d14808 v h) b7 (neg2 b4) b8 (neg2 b476) b217 (neg2 b2) b212
  have b280 : ¬ v 280 := u3x0 h.g15.c1330 (neg2 b101) b25
  have b328 : ¬ v 328 := u3x0 h.g19.c1702 (neg2 b101) b25
  have b58 : ¬ v 58 := u8x2 (d14259 v h) (neg2 b101) b1 b25 b327 b279 (neg2 b62) (neg2 b84)
  have b81 : ¬ v 81 := u10x2 (d10540 v h) b7 b280 (neg2 b62) b1 b70 b328 b279 b33 b327
  have b98 : v 98 := u8x0 (d14397 v h) b58 (neg2 b35) b91 (neg2 b27) (neg2 b61) b33 b25
  have b14 : v 14 := u15x0 (d14461 v h) b279 b91 b327 (neg2 b35) b81 b10 b1 (neg2 b476) (neg2 b61) b33 b8 b25 (neg2 b85) (neg2 b84)
  have b214 : ¬ v 214 := u2x0 h.g12.c1068 (neg2 b98)
  have b13 : ¬ v 13 := u4x1 h.g0.c12 (neg2 b2) (neg2 b4) (neg2 b14)
  have b213 : v 213 := u6x3 (d9856 v h) b80 (neg2 b57) b7 b212 b214
  exact u2x2 h.g12.c1066 (neg2 b213) b13

theorem d14948 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ v 63 ∨ ¬ v 4 ∨ ¬ v 444 ∨ ¬ v 36 ∨ v 8 ∨ ¬ v 21 ∨ v 25 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 138 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b29 : ¬ v 29 := u13x0 (d14947 v h) (neg2 b35) b63 (neg2 b4) (neg2 b444) b8 (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b138 (neg2 b69)
  have b208 : v 208 := u3x0 (d14252 v h) b29 (neg2 b69)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b91 : ¬ v 91 := u5x0 (d14924 v h) (neg2 b35) (neg2 b208) (neg2 b36) (neg2 b173)
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b351 : ¬ v 351 := u3x0 h.g21.c1875 (neg2 b94) b29
  have b303 : ¬ v 303 := u3x0 h.g17.c1503 (neg2 b94) b29
  have b101 : ¬ v 101 := u4x1 (d14810 v h) b29 (neg2 b94) b242
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b7 : v 7 := u8x1 (d14808 v h) b101 (neg2 b4) b8 (neg2 b476) b217 (neg2 b2) b212
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  exact u15x15 (d14925 v h) b9 b91 (neg2 b35) b352 b304 b303 b351 b243 b508 (neg2 b27) (neg2 b61) b25 (neg2 b62) b33 (neg2 b69)

theorem d14949 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 35 ∨ v 63 ∨ ¬ v 4 ∨ ¬ v 444 ∨ ¬ v 36 ∨ ¬ v 21 ∨ v 59 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b64 : ¬ v 64 := u5x0 (d14913 v h) (neg2 b29) (neg2 b444) (neg2 b21) (neg2 b476)
  have b5 : ¬ v 5 := u10x3 (d14467 v h) (neg2 b29) b63 (neg2 b21) b1 b373 (neg2 b476) (neg2 b444) b33 (neg2 b84)
  have b380 : v 380 := u2x0 h.g30.c2653 b64
  have b540 : ¬ v 540 := u2x0 h.g31.c2677 b64
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b9 : v 9 := u7x2 (d13534 v h) b63 b33 b540 b373 b1 (neg2 b84)
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b10 : ¬ v 10 := u4x3 h.g0.c10 (neg2 b2) (neg2 b9) (neg2 b4)
  have b378 : ¬ v 378 := u14x1 (d14453 v h) b35 (neg2 b36) b7 b508 (neg2 b21) b123 b192 b59 (neg2 b444) b33 (neg2 b20) b172 (neg2 b69)
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b149 : v 149 := u14x1 (d14938 v h) b378 b328 b280 b253 b248 b10 (neg2 b380) (neg2 b4) (neg2 b21) b59 (neg2 b62) b18 (neg2 b69)
  exact u2x2 h.g9.c805 (neg2 b149) b99

theorem d14950 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ ¬ v 36 ∨ v 8 ∨ ¬ v 21 ∨ v 25 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b354 : ¬ v 354 := u2x0 h.g21.c1890 (neg2 b62)
  have b306 : ¬ v 306 := u2x0 h.g17.c1518 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b4 : v 4 := u11x0 (d14927 v h) (neg2 b444) (neg2 b36) b8 (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b63 : ¬ v 63 := u11x0 (d14946 v h) (neg2 b444) (neg2 b36) b8 (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b35 : ¬ v 35 := u13x0 (d14948 v h) b63 (neg2 b4) (neg2 b444) (neg2 b36) b8 (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b138 (neg2 b69)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b58 : ¬ v 58 := u8x1 (d14220 v h) b1 b328 b280 b279 b327 (neg2 b62) (neg2 b84)
  have b29 : ¬ v 29 := u13x0 (d14949 v h) b35 b63 (neg2 b4) (neg2 b444) (neg2 b36) (neg2 b21) b59 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b208 : v 208 := u3x0 (d14252 v h) b29 (neg2 b69)
  have b101 : ¬ v 101 := u4x0 (d10462 v h) b29 b243 b242
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b7 : v 7 := u8x1 (d14808 v h) b101 (neg2 b4) b8 (neg2 b476) b217 (neg2 b2) b212
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  have b540 : v 540 := u7x3 (d13534 v h) b63 b33 b9 b373 b1 (neg2 b84)
  have b64 : v 64 := u2x1 h.g31.c2677 (neg2 b540)
  have b5 : v 5 := u3x2 h.g31.c2681 (neg2 b540) (neg2 b61)
  have b307 : ¬ v 307 := u2x0 h.g17.c1530 (neg2 b64)
  have b355 : ¬ v 355 := u2x0 h.g21.c1902 (neg2 b64)
  have b30 : v 30 := u3x2 h.g28.c2431 (neg2 b476) (neg2 b64)
  have b22 : v 22 := u3x2 h.g26.c2305 (neg2 b444) (neg2 b64)
  have b96 : ¬ v 96 := u5x0 (d4828 v h) (neg2 b208) (neg2 b5) (neg2 b173) (neg2 b7)
  have b11 : ¬ v 11 := u4x1 h.g0.c72 (neg2 b5) (neg2 b27) (neg2 b30)
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  have b157 : ¬ v 157 := u2x0 h.g9.c829 b38
  have b358 : ¬ v 358 := u3x0 h.g22.c1929 (neg2 b102) b38
  have b310 : ¬ v 310 := u3x0 h.g17.c1557 (neg2 b102) b38
  have b123 : v 123 := u6x4 (d9796 v h) b58 (neg2 b75) b124 b33 b122
  have b78 : v 78 := u6x0 (d9820 v h) (neg2 b75) b158 b159 b157 b34
  have b305 : ¬ v 305 := u5x2 (d10042 v h) b96 b310 b307 b306
  have b91 : v 91 := u2x1 h.g8.c692 (neg2 b123)
  have b543 : ¬ v 543 := u2x0 h.g31.c2705 (neg2 b78)
  have b546 : v 546 := u5x1 (d10135 v h) b305 b544 b543 (neg2 b85)
  have b353 : ¬ v 353 := u6x4 (d10103 v h) b11 (neg2 b91) b354 b355 b358
  exact u2x2 h.g31.c2735 (neg2 b546) b353

theorem d14951 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ ¬ v 35 ∨ ¬ v 36 ∨ v 8 ∨ ¬ v 21 ∨ v 25 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b19 : ¬ v 19 := u4x0 h.g4.c350 (neg2 b20) (neg2 b35) (neg2 b36)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b444 : ¬ v 444 := u10x0 (d14950 v h) (neg2 b36) b8 (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b411 : v 411 := u8x2 (d14547 v h) b18 b576 b19 (neg2 b62) b444 b8 (neg2 b69)
  have b78 : ¬ v 78 := u2x1 h.g24.c2160 (neg2 b411)
  have b58 : ¬ v 58 := u2x1 h.g24.c2159 (neg2 b411)
  have b92 : v 92 := u14x12 (d14611 v h) b99 b78 (neg2 b75) (neg2 b74) (neg2 b73) (neg2 b35) (neg2 b29) (neg2 b36) (neg2 b27) (neg2 b21) b18 (neg2 b20) b148
  have b91 : v 91 := u10x9 (d14242 v h) b58 b119 b25 (neg2 b27) b124 (neg2 b35) (neg2 b75) (neg2 b74) b33
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b5 : v 5 := u3x2 h.g10.c906 (neg2 b173) (neg2 b91)
  have b7 : v 7 := u11x0 (d13868 v h) b80 (neg2 b62) (neg2 b21) b33 b8 b18 (neg2 b20) (neg2 b5) (neg2 b6) (neg2 b69)
  exact u4x4 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b35) (neg2 b36)

theorem d14952 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 27 ∨ ¬ v 35 ∨ v 612 ∨ v 4 ∨ v 444 ∨ ¬ v 36 ∨ v 8 ∨ ¬ v 21 ∨ v 25 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 507 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b19 : ¬ v 19 := u4x0 h.g4.c350 (neg2 b20) (neg2 b35) (neg2 b36)
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b571 : ¬ v 571 := u3x0 h.g34.c3009 (neg2 b376) b4
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b572 : ¬ v 572 := u3x0 h.g34.c3020 (neg2 b62) b8
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b1 : v 1 := u8x1 (d14259 v h) (neg2 b101) (neg2 b58) b25 b327 b279 (neg2 b62) (neg2 b84)
  have b6 : v 6 := u13x2 (d14917 v h) (neg2 b35) (neg2 b378) (neg2 b29) b4 (neg2 b27) (neg2 b36) b8 (neg2 b21) (neg2 b20) (neg2 b62) b18 (neg2 b69)
  have b576 : v 576 := u10x7 (d13085 v h) b19 b443 b575 b411 b8 (neg2 b62) (neg2 b93) b444 b18
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b10 : ¬ v 10 := u4x1 h.g2.c211 (neg2 b6) (neg2 b27) (neg2 b29)
  have b65 : ¬ v 65 := u21x5 (d14255 v h) (neg2 b58) b37 b10 (neg2 b21) b612 b99 b444 (neg2 b102) b571 b411 (neg2 b35) b572 b339 b291 b18 (neg2 b476) b507 b5 (neg2 b6) (neg2 b69)
  exact u2x2 h.g35.c3056 (neg2 b576) b65

theorem d14953 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 35 ∨ v 612 ∨ v 4 ∨ ¬ v 36 ∨ v 8 ∨ ¬ v 21 ∨ v 25 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b444 : ¬ v 444 := u10x0 (d14950 v h) (neg2 b36) b8 (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b58 : ¬ v 58 := u15x0 (d14952 v h) (neg2 b27) (neg2 b35) b612 b4 b444 (neg2 b36) b8 (neg2 b21) b25 (neg2 b20) (neg2 b476) b507 b18 (neg2 b69)
  have b91 : v 91 := u10x9 (d14242 v h) b58 b119 b25 (neg2 b27) b124 (neg2 b35) (neg2 b75) (neg2 b74) b33
  have b5 : v 5 := u3x2 h.g10.c906 (neg2 b173) (neg2 b91)
  have b6 : v 6 := u13x11 (d14556 v h) b18 (neg2 b5) b99 (neg2 b102) (neg2 b21) (neg2 b27) b373 (neg2 b476) b444 b33 b8 (neg2 b69)
  have b7 : ¬ v 7 := u4x1 h.g1.c98 (neg2 b5) (neg2 b35) (neg2 b36)
  exact u11x11 (d13868 v h) b7 b80 (neg2 b62) (neg2 b21) b33 b8 b18 (neg2 b20) (neg2 b5) (neg2 b6) (neg2 b69)

theorem d14954 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 118 ∨ v 4 ∨ v 149 ∨ ¬ v 29 ∨ ¬ v 101 ∨ v 243 ∨ ¬ v 21 ∨ v 25 ∨ ¬ v 62 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : ¬ v 58 := fun z => rejected (Or.inl z)
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b330 : ¬ v 330 := u2x0 h.g19.c1710 (neg2 b62)
  have b282 : ¬ v 282 := u2x0 h.g15.c1338 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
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
  have b117 : v 117 := u6x3 (d9793 v h) b58 (neg2 b74) b119 b25 b118
  have b30 : v 30 := u2x1 h.g7.c677 (neg2 b117)
  have b22 : ¬ v 22 := u4x1 h.g4.c331 (neg2 b21) (neg2 b29) (neg2 b30)
  have b112 : ¬ v 112 := u2x0 h.g7.c663 b22
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b114 : v 114 := u6x2 (d9788 v h) b58 (neg2 b73) b113 b17 b112
  have b78 : v 78 := u6x0 (d9812 v h) (neg2 b73) b149 b147 b148 b18
  have b98 : v 98 := u2x1 h.g7.c667 (neg2 b114)
  have b26 : v 26 := u9x2 (d14246 v h) (neg2 b101) (neg2 b78) b4 (neg2 b85) b333 b285 b330 b282
  have b9 : v 9 := u5x1 (d10004 v h) (neg2 b98) b243 b242 b241
  exact u4x4 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b26) (neg2 b29)

theorem d14955 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ v 27 ∨ v 339 ∨ v 291 ∨ v 4 ∨ ¬ v 101 ∨ v 444 ∨ v 544 ∨ v 25 ∨ ¬ v 62 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b5 : v 5 := u10x8 (d14193 v h) b27 (neg2 b58) (neg2 b101) b444 b443 b339 b291 (neg2 b62) (neg2 b84)
  have b1 : v 1 := u8x1 (d14259 v h) (neg2 b101) (neg2 b58) b25 b327 b279 (neg2 b62) (neg2 b84)
  have b6 : v 6 := u8x6 (d14573 v h) b4 b411 b18 b544 b444 (neg2 b85) b60
  exact u4x4 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3) (neg2 b6)

theorem d14956 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ v 612 ∨ v 4 ∨ ¬ v 36 ∨ v 8 ∨ ¬ v 21 ∨ v 25 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b444 : ¬ v 444 := u10x0 (d14950 v h) (neg2 b36) b8 (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b330 : ¬ v 330 := u2x0 h.g19.c1710 (neg2 b62)
  have b282 : ¬ v 282 := u2x0 h.g15.c1338 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b19 : ¬ v 19 := u4x0 h.g4.c350 (neg2 b20) (neg2 b35) (neg2 b36)
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b27 : ¬ v 27 := u13x0 (d14953 v h) (neg2 b35) b612 b4 (neg2 b36) b8 (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b58 : ¬ v 58 := u12x0 (d14955 v h) b27 b339 b291 b4 (neg2 b101) b444 b544 b25 (neg2 b62) b18 (neg2 b69)
  have b118 : v 118 := u12x1 (d14954 v h) b58 b4 b149 (neg2 b29) (neg2 b101) b243 (neg2 b21) b25 (neg2 b62) b18 (neg2 b69)
  have b91 : v 91 := u2x1 h.g7.c678 (neg2 b118)
  have b5 : v 5 := u3x2 h.g10.c906 (neg2 b173) (neg2 b91)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b7 : ¬ v 7 := u4x1 h.g1.c98 (neg2 b5) (neg2 b35) (neg2 b36)
  have b158 : v 158 := u16x1 (d14243 v h) b34 b4 (neg2 b36) (neg2 b102) b149 (neg2 b85) b333 b285 b18 (neg2 b20) b330 b282 (neg2 b75) (neg2 b73) b148
  have b6 : ¬ v 6 := u11x9 (d13868 v h) b7 b80 (neg2 b62) (neg2 b21) b33 b8 b18 (neg2 b20) (neg2 b5) (neg2 b69)
  have b92 : v 92 := u2x1 h.g9.c830 (neg2 b158)
  exact u3x3 h.g10.c907 (neg2 b173) (neg2 b92) b6

theorem d14957 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ v 19 ∨ v 35 ∨ v 4 ∨ ¬ v 102 ∨ ¬ v 101 ∨ v 444 ∨ v 544 ∨ v 25 ∨ ¬ v 62 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b5 : v 5 := u10x8 (d14155 v h) (neg2 b58) b444 b443 b339 b291 (neg2 b102) b35 (neg2 b62) (neg2 b84)
  have b1 : v 1 := u8x1 (d14259 v h) (neg2 b101) (neg2 b58) b25 b327 b279 (neg2 b62) (neg2 b84)
  have b6 : v 6 := u8x6 (d14573 v h) b4 b411 b18 b544 b444 (neg2 b85) b60
  exact u4x4 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3) (neg2 b6)

theorem d14958 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ v 35 ∨ v 301 ∨ v 349 ∨ v 4 ∨ v 304 ∨ v 444 ∨ v 8 ∨ ¬ v 21 ∨ v 25 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b301 : ¬ v 301 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b349 : ¬ v 349 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b304 : ¬ v 304 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b352 : ¬ v 352 := u3x0 (d13653 v h) b208 (neg2 b69)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  have b58 : ¬ v 58 := u12x0 (d14957 v h) b19 b35 b4 (neg2 b102) (neg2 b101) b444 b544 b25 (neg2 b62) b18 (neg2 b69)
  have b118 : v 118 := u12x1 (d14954 v h) b58 b4 b149 (neg2 b29) (neg2 b101) b243 (neg2 b21) b25 (neg2 b62) b18 (neg2 b69)
  have b94 : ¬ v 94 := u2x1 h.g8.c679 (neg2 b118)
  have b91 : v 91 := u2x1 h.g7.c678 (neg2 b118)
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b5 : v 5 := u3x2 h.g10.c906 (neg2 b173) (neg2 b91)
  have b219 : v 219 := u6x3 (d9860 v h) b80 (neg2 b72) b218 b8 b217
  have b6 : v 6 := u13x11 (d14556 v h) b18 (neg2 b5) b99 (neg2 b102) (neg2 b21) (neg2 b27) b373 (neg2 b476) b444 b33 b8 (neg2 b69)
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b10 : ¬ v 10 := u4x1 h.g2.c211 (neg2 b6) (neg2 b27) (neg2 b29)
  have b15 : ¬ v 15 := u4x1 h.g0.c18 (neg2 b5) (neg2 b6) (neg2 b16)
  have b351 : ¬ v 351 := u3x0 h.g21.c1872 (neg2 b91) b9
  have b303 : ¬ v 303 := u3x0 h.g17.c1500 (neg2 b91) b9
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b508 : v 508 := u11x2 (d14848 v h) b10 b304 b352 b351 b303 b301 b349 (neg2 b62) b507 (neg2 b85)
  have b81 : v 81 := u6x0 (d9880 v h) (neg2 b57) b248 b249 b9 b247
  exact u2x2 h.g29.c2552 (neg2 b508) (neg2 b81)

theorem d14959 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 16 ∨ v 213 ∨ v 248 ∨ ¬ v 101 ∨ ¬ v 21 ∨ v 25 ∨ ¬ v 20 ∨ ¬ v 476 ∨ ¬ v 3 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b248 : ¬ v 248 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b1 : v 1 := u8x1 (d14259 v h) (neg2 b101) (neg2 b58) b25 b327 b279 (neg2 b62) (neg2 b84)
  have b15 : ¬ v 15 := u4x1 h.g0.c7 (neg2 b1) (neg2 b3) (neg2 b16)
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b9 : v 9 := u6x4 (d9881 v h) (neg2 b58) (neg2 b57) b248 b249 b247
  have b7 : v 7 := u6x2 (d9856 v h) b80 (neg2 b57) b213 b212 b214
  exact u4x4 h.g0.c47 (neg2 b7) (neg2 b9) (neg2 b20) (neg2 b21)

theorem d14960 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 377 ∨ v 4 ∨ v 444 ∨ v 544 ∨ ¬ v 85 ∨ v 18 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b411 : v 411 := u8x1 (d14573 v h) b4 b18 b544 b444 (neg2 b85) b6 b60
  exact u3x3 h.g24.c2167 (neg2 b411) (neg2 b377) b6

theorem d14961 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ v 4 ∨ ¬ v 36 ∨ v 8 ∨ ¬ v 21 ∨ v 25 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b444 : ¬ v 444 := u10x0 (d14950 v h) (neg2 b36) b8 (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b352 : ¬ v 352 := u3x0 (d13653 v h) b208 (neg2 b69)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b348 : ¬ v 348 := u2x0 h.g21.c1845 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b349 : ¬ v 349 := u2x0 h.g21.c1857 (neg2 b63)
  have b301 : ¬ v 301 := u2x0 h.g17.c1485 (neg2 b63)
  have b612 : ¬ v 612 := u3x0 h.g39.c3441 (neg2 b63) b37
  have b35 : ¬ v 35 := u12x0 (d14956 v h) b612 b4 (neg2 b36) b8 (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b27 : ¬ v 27 := u14x0 (d14958 v h) b35 b301 b349 b4 b304 b444 b8 (neg2 b21) b25 (neg2 b476) b33 b18 (neg2 b69)
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b61 : ¬ v 61 := u3x1 h.g27.c2429 (neg2 b476) b27
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b219 : v 219 := u6x3 (d9860 v h) b80 (neg2 b72) b218 b8 b217
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b58 : ¬ v 58 := u11x0 (d14959 v h) (neg2 b16) b213 b248 (neg2 b101) (neg2 b21) b25 (neg2 b20) (neg2 b476) (neg2 b3) (neg2 b69)
  have b118 : v 118 := u12x1 (d14954 v h) b58 b4 b149 (neg2 b29) (neg2 b101) b243 (neg2 b21) b25 (neg2 b62) b18 (neg2 b69)
  have b91 : v 91 := u2x1 h.g7.c678 (neg2 b118)
  have b5 : v 5 := u3x2 h.g10.c906 (neg2 b173) (neg2 b91)
  have b6 : v 6 := u8x0 (d14960 v h) (neg2 b377) b4 b444 b544 (neg2 b85) b18 b60
  have b15 : ¬ v 15 := u4x1 h.g0.c18 (neg2 b5) (neg2 b6) (neg2 b16)
  have b7 : v 7 := u11x0 (d13868 v h) b80 (neg2 b62) (neg2 b21) b33 b8 b18 (neg2 b20) (neg2 b5) (neg2 b6) (neg2 b69)
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  have b351 : ¬ v 351 := u3x0 h.g21.c1872 (neg2 b91) b9
  have b81 : v 81 := u6x0 (d9880 v h) (neg2 b57) b248 b249 b9 b247
  have b347 : ¬ v 347 := u7x3 (d10092 v h) b9 (neg2 b84) b352 b349 b351 b348
  have b411 : ¬ v 411 := u2x0 h.g24.c2163 (neg2 b81)
  have b508 : ¬ v 508 := u2x0 h.g29.c2552 (neg2 b81)
  exact u9x9 (d13822 v h) b508 b612 b347 b37 b34 (neg2 b102) b411 b507 b60

theorem d14962 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ v 4 ∨ ¬ v 36 ∨ v 8 ∨ ¬ v 21 ∨ v 25 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b63 : ¬ v 63 := u11x0 (d14961 v h) b4 (neg2 b36) b8 (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b10 : v 10 := u9x1 (d14484 v h) b63 b4 (neg2 b62) b544 b507 b8 (neg2 b85) b60
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b444 : ¬ v 444 := u10x0 (d14950 v h) (neg2 b36) b8 (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b61 : ¬ v 61 := u11x0 (d14951 v h) (neg2 b35) (neg2 b36) b8 (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b612 : v 612 := u12x1 (d14956 v h) (neg2 b35) b4 (neg2 b36) b8 (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b6 : v 6 := u8x0 (d14960 v h) (neg2 b377) b4 b444 b544 (neg2 b85) b18 b60
  have b32 : v 32 := u3x2 h.g28.c2433 (neg2 b476) (neg2 b66)
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b16 : ¬ v 16 := u4x1 h.g2.c221 (neg2 b10) (neg2 b29) (neg2 b32)
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  exact u6x6 (d9860 v h) b80 (neg2 b72) b218 b219 b8 b217

theorem d14963 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ v 340 ∨ v 292 ∨ ¬ v 10 ∨ v 4 ∨ ¬ v 29 ∨ v 444 ∨ v 8 ∨ ¬ v 21 ∨ ¬ v 62 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inl z))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  have b6 : ¬ v 6 := u4x0 h.g2.c211 (neg2 b10) (neg2 b27) (neg2 b29)
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b411 : v 411 := u8x1 (d14573 v h) b4 b18 b544 b444 (neg2 b85) b6 b60
  have b378 : v 378 := u10x0 (d14563 v h) b443 b340 b292 b339 b291 (neg2 b62) b444 (neg2 b85) b6
  exact u3x3 h.g24.c2168 (neg2 b411) (neg2 b378) b8

theorem d14964 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 36 ∨ v 8 ∨ ¬ v 21 ∨ v 25 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b444 : ¬ v 444 := u10x0 (d14950 v h) (neg2 b36) b8 (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b63 : ¬ v 63 := u11x0 (d14961 v h) b4 (neg2 b36) b8 (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b10 : v 10 := u9x1 (d14484 v h) b63 b4 (neg2 b62) b544 b507 b8 (neg2 b85) b60
  have b35 : ¬ v 35 := u11x0 (d14962 v h) b4 (neg2 b36) b8 (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b27 : ¬ v 27 := u12x0 (d14963 v h) b340 b292 (neg2 b10) b4 (neg2 b29) b444 b8 (neg2 b21) (neg2 b62) b18 (neg2 b69)
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b61 : ¬ v 61 := u3x1 h.g27.c2429 (neg2 b476) b27
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b219 : v 219 := u6x3 (d9860 v h) b80 (neg2 b72) b218 b8 b217
  have b6 : v 6 := u8x0 (d14960 v h) (neg2 b377) b4 b444 b544 (neg2 b85) b18 b60
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b58 : ¬ v 58 := u11x0 (d14959 v h) (neg2 b16) b213 b248 (neg2 b101) (neg2 b21) b25 (neg2 b20) (neg2 b476) (neg2 b3) (neg2 b69)
  have b24 : ¬ v 24 := u4x3 h.g2.c193 (neg2 b10) (neg2 b16) (neg2 b21)
  have b118 : v 118 := u12x1 (d14954 v h) b58 b4 b149 (neg2 b29) (neg2 b101) b243 (neg2 b21) b25 (neg2 b62) b18 (neg2 b69)
  have b114 : ¬ v 114 := u2x0 h.g7.c669 b24
  have b91 : v 91 := u2x1 h.g7.c678 (neg2 b118)
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b5 : v 5 := u3x2 h.g10.c906 (neg2 b173) (neg2 b91)
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b9 : ¬ v 9 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b10)
  have b30 : ¬ v 30 := u4x3 h.g4.c331 (neg2 b21) (neg2 b22) (neg2 b29)
  have b540 : v 540 := u7x3 (d13534 v h) b63 b33 b9 b373 b1 (neg2 b84)
  have b64 : ¬ v 64 := u3x1 h.g28.c2431 (neg2 b476) b30
  exact u2x2 h.g31.c2677 (neg2 b540) b64

theorem d14965 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 35 ∨ ¬ v 4 ∨ v 444 ∨ v 8 ∨ ¬ v 21 ∨ v 25 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b58 : ¬ v 58 := u8x2 (d14259 v h) (neg2 b101) b1 b25 b327 b279 (neg2 b62) (neg2 b84)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b91 : v 91 := u10x9 (d14242 v h) b58 b119 b25 (neg2 b27) b124 (neg2 b35) (neg2 b75) (neg2 b74) b33
  have b5 : v 5 := u3x2 h.g10.c906 (neg2 b173) (neg2 b91)
  have b6 : ¬ v 6 := u4x3 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b4)
  exact u13x13 (d14556 v h) b18 (neg2 b5) b99 (neg2 b102) (neg2 b21) (neg2 b27) b373 (neg2 b476) b444 b33 b8 b6 (neg2 b69)

theorem d14966 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 36 ∨ v 8 ∨ ¬ v 21 ∨ v 25 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b444 : ¬ v 444 := u10x0 (d14950 v h) (neg2 b36) b8 (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b4 : v 4 := u10x0 (d14964 v h) (neg2 b36) b8 (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b58 : ¬ v 58 := u8x2 (d14259 v h) (neg2 b101) b1 b25 b327 b279 (neg2 b62) (neg2 b84)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b27 : ¬ v 27 := u11x0 (d14965 v h) (neg2 b35) (neg2 b4) b444 b8 (neg2 b21) b25 (neg2 b476) b33 b18 (neg2 b69)
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b219 : v 219 := u6x3 (d9860 v h) b80 (neg2 b72) b218 b8 b217
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b15 : ¬ v 15 := u4x1 h.g0.c13 (neg2 b2) (neg2 b4) (neg2 b16)
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b7 : v 7 := u6x2 (d9856 v h) b80 (neg2 b57) b213 b212 b214
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  have b5 : ¬ v 5 := u4x0 h.g1.c98 (neg2 b7) (neg2 b35) (neg2 b36)
  have b98 : ¬ v 98 := u5x0 (d10004 v h) b9 b243 b242 b241
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  exact u4x4 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36) (neg2 b38)

theorem d14967 (v : Nat → Prop) (h : Inputs v) : ¬ v 98 ∨ v 208 ∨ ¬ v 21 ∨ ¬ v 20 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b98 : v 98 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b9 : v 9 := u5x1 (d10004 v h) (neg2 b98) b243 b242 b241
  have b7 : v 7 := u5x1 (d10323 v h) (neg2 b98) b208 b207 b206
  exact u4x4 h.g0.c47 (neg2 b7) (neg2 b9) (neg2 b20) (neg2 b21)

theorem d14968 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ v 8 ∨ ¬ v 21 ∨ v 25 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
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
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b444 : ¬ v 444 := u10x0 (d14950 v h) (neg2 b36) b8 (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b159 : ¬ v 159 := u2x0 h.g9.c833 b99
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b4 : v 4 := u10x0 (d14964 v h) (neg2 b36) b8 (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b58 : ¬ v 58 := u8x2 (d14259 v h) (neg2 b101) b1 b25 b327 b279 (neg2 b62) (neg2 b84)
  have b35 : ¬ v 35 := u10x0 (d14966 v h) (neg2 b36) b8 (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b98 : ¬ v 98 := u5x0 (d14967 v h) b208 (neg2 b21) (neg2 b20) (neg2 b69)
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b30 : ¬ v 30 := u4x3 h.g4.c331 (neg2 b21) (neg2 b22) (neg2 b29)
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  have b157 : ¬ v 157 := u2x0 h.g9.c829 b38
  have b117 : ¬ v 117 := u2x0 h.g7.c677 b30
  have b123 : v 123 := u6x4 (d9796 v h) b58 (neg2 b75) b124 b33 b122
  have b118 : v 118 := u6x5 (d9793 v h) b58 (neg2 b74) b119 b117 b25
  have b91 : v 91 := u2x1 h.g8.c692 (neg2 b123)
  have b94 : ¬ v 94 := u2x1 h.g8.c679 (neg2 b118)
  have b213 : ¬ v 213 := u2x0 h.g12.c1065 (neg2 b91)
  have b5 : v 5 := u3x2 h.g10.c906 (neg2 b173) (neg2 b91)
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b6 : ¬ v 6 := u4x3 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b4)
  have b219 : v 219 := u6x3 (d9860 v h) b80 (neg2 b72) b218 b8 b217
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b15 : ¬ v 15 := u4x1 h.g0.c13 (neg2 b2) (neg2 b4) (neg2 b16)
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b7 : v 7 := u6x2 (d9856 v h) b80 (neg2 b57) b213 b212 b214
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  have b81 : ¬ v 81 := u6x0 (d9821 v h) (neg2 b75) b158 b159 b157 b34
  exact u6x6 (d9880 v h) b81 (neg2 b57) b248 b249 b9 b247

theorem d14973 (v : Nat → Prop) (h : Inputs v) : v 98 ∨ v 58 ∨ ¬ v 29 ∨ v 118 ∨ ¬ v 21 ∨ v 25 ∨ ¬ v 62 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b98 : ¬ v 98 := fun z => rejected (Or.inl z)
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b119 : ¬ v 119 := u2x0 h.g8.c681 b98
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b117 : v 117 := u6x3 (d9793 v h) b58 (neg2 b74) b119 b25 b118
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b30 : v 30 := u2x1 h.g7.c677 (neg2 b117)
  exact u4x4 h.g4.c331 (neg2 b21) (neg2 b22) (neg2 b29) (neg2 b30)

theorem d14974 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 123 ∨ ¬ v 29 ∨ v 4 ∨ v 8 ∨ ¬ v 21 ∨ v 25 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : ¬ v 58 := fun z => rejected (Or.inl z)
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b36 : ¬ v 36 := u9x0 (d14968 v h) b8 (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b444 : v 444 := u5x3 (d7213 v h) (neg2 b476) b443 (neg2 b208) (neg2 b173)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b27 : v 27 := u4x2 (d8494 v h) (neg2 b62) b36 b172
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b64 : ¬ v 64 := u5x0 (d14913 v h) (neg2 b29) (neg2 b444) (neg2 b21) (neg2 b476)
  have b380 : v 380 := u2x0 h.g30.c2653 b64
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b580 : ¬ v 580 := u3x0 h.g35.c3102 (neg2 b62) b28
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b228 : v 228 := u6x5 (d9868 v h) b80 (neg2 b75) b36 b229 b227
  have b39 : v 39 := u2x1 h.g12.c1108 (neg2 b228)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b118 : ¬ v 118 := u2x0 h.g8.c679 (neg2 b94)
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b579 : ¬ v 579 := u2x0 (d8417 v h) b25
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b98 : v 98 := u8x0 (d14973 v h) b58 (neg2 b29) b118 (neg2 b21) b25 (neg2 b62) (neg2 b69)
  have b214 : ¬ v 214 := u2x0 h.g12.c1068 (neg2 b98)
  have b9 : v 9 := u5x1 (d10004 v h) (neg2 b98) b243 b242 b241
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b213 : v 213 := u6x3 (d9856 v h) b80 (neg2 b57) b7 b212 b214
  have b411 : v 411 := u12x2 (d14900 v h) b26 (neg2 b94) b576 b580 (neg2 b29) b4 b544 (neg2 b21) b579 b18 (neg2 b69)
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  have b375 : ¬ v 375 := u4x2 h.g40.c3561 (neg2 b69) (neg2 b137) (neg2 b411)
  have b374 : ¬ v 374 := u4x2 h.g40.c3560 (neg2 b69) (neg2 b137) (neg2 b411)
  have b11 : ¬ v 11 := u4x0 h.g1.c110 (neg2 b13) (neg2 b38) (neg2 b39)
  exact u5x5 (d10303 v h) b11 (neg2 b380) b374 b375 b373

theorem d14975 (v : Nat → Prop) (h : Inputs v) : v 123 ∨ ¬ v 29 ∨ v 4 ∨ v 8 ∨ ¬ v 21 ∨ v 25 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b123 : ¬ v 123 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b36 : ¬ v 36 := u9x0 (d14968 v h) b8 (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b444 : v 444 := u5x3 (d7213 v h) (neg2 b476) b443 (neg2 b208) (neg2 b173)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b27 : v 27 := u4x2 (d8494 v h) (neg2 b62) b36 b172
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b580 : ¬ v 580 := u3x0 h.g35.c3102 (neg2 b62) b28
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b228 : v 228 := u6x5 (d9868 v h) b80 (neg2 b75) b36 b229 b227
  have b39 : v 39 := u2x1 h.g12.c1108 (neg2 b228)
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b612 : ¬ v 612 := u3x0 h.g39.c3440 (neg2 b62) b36
  have b508 : ¬ v 508 := u3x0 h.g29.c2556 (neg2 b62) b36
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b579 : ¬ v 579 := u2x0 (d8417 v h) b25
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b58 : v 58 := u12x0 (d14974 v h) b123 (neg2 b29) b4 b8 (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b1 : v 1 := u15x0 (d14274 v h) (neg2 b21) b59 b25 (neg2 b39) b508 b612 (neg2 b444) (neg2 b58) (neg2 b102) (neg2 b20) (neg2 b62) b33 b123 (neg2 b69)
  have b26 : v 26 := u12x0 (d14900 v h) (neg2 b94) b411 b576 b580 (neg2 b29) b4 b544 (neg2 b21) b579 b18 (neg2 b69)
  have b10 : v 10 := u10x3 (d14451 v h) b4 b508 (neg2 b379) (neg2 b62) b544 b507 b8 (neg2 b85) b60
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b6 : ¬ v 6 := u4x0 h.g2.c211 (neg2 b10) (neg2 b27) (neg2 b29)
  have b249 : v 249 := u6x3 (d9881 v h) (neg2 b58) (neg2 b57) b248 b9 b247
  have b15 : v 15 := u2x1 h.g13.c1207 (neg2 b249)
  have b16 : ¬ v 16 := u4x3 h.g0.c7 (neg2 b1) (neg2 b15) (neg2 b3)
  have b184 : ¬ v 184 := u2x0 h.g11.c945 b16
  have b183 : v 183 := u6x3 (d9836 v h) b79 (neg2 b72) b184 b182 b6
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b23 : ¬ v 23 := u4x3 h.g2.c192 (neg2 b10) (neg2 b14) (neg2 b21)
  have b13 : ¬ v 13 := u4x1 h.g0.c6 (neg2 b1) (neg2 b3) (neg2 b14)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b179 : v 179 := u6x2 (d9832 v h) b79 (neg2 b57) b177 b5 b178
  have b100 : v 100 := u2x1 h.g10.c929 (neg2 b179)
  have b316 : ¬ v 316 := u3x0 h.g18.c1601 (neg2 b100) b23
  have b364 : ¬ v 364 := u3x0 h.g22.c1973 (neg2 b100) b23
  exact u14x14 (d14270 v h) (neg2 b58) b316 b364 b328 b280 b576 b327 b279 (neg2 b14) b8 b19 b18 (neg2 b62) (neg2 b69)

theorem d14976 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 4 ∨ v 8 ∨ ¬ v 21 ∨ v 25 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b36 : ¬ v 36 := u9x0 (d14968 v h) b8 (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b444 : v 444 := u5x3 (d7213 v h) (neg2 b476) b443 (neg2 b208) (neg2 b173)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b118 : ¬ v 118 := u2x0 h.g8.c679 (neg2 b94)
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b27 : v 27 := u4x2 (d8494 v h) (neg2 b62) b36 b172
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b579 : ¬ v 579 := u2x0 (d8417 v h) b25
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  have b580 : ¬ v 580 := u3x0 h.g35.c3102 (neg2 b62) b28
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b123 : v 123 := u11x0 (d14975 v h) (neg2 b29) b4 b8 (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b91 : v 91 := u2x1 h.g8.c692 (neg2 b123)
  have b5 : v 5 := u3x2 h.g10.c906 (neg2 b173) (neg2 b91)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b411 : v 411 := u12x2 (d14900 v h) b26 (neg2 b94) b576 b580 (neg2 b29) b4 b544 (neg2 b21) b579 b18 (neg2 b69)
  have b98 : ¬ v 98 := u5x0 (d10004 v h) b9 b243 b242 b241
  have b58 : ¬ v 58 := u2x1 h.g24.c2159 (neg2 b411)
  exact u8x8 (d14973 v h) b98 b58 (neg2 b29) b118 (neg2 b21) b25 (neg2 b62) (neg2 b69)

theorem d14977 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 22 ∨ v 576 ∨ ¬ v 381 ∨ v 9 ∨ v 101 ∨ v 63 ∨ ¬ v 102 ∨ v 79 ∨ ¬ v 61 ∨ v 612 ∨ v 508 ∨ v 8 ∨ v 373 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ ¬ v 85 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b381 : v 381 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b218 : v 218 := u6x2 (d9860 v h) b80 (neg2 b72) b219 b8 b217
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b540 : ¬ v 540 := u3x0 h.g31.c2681 (neg2 b61) b5
  have b1 : v 1 := u7x5 (d13534 v h) b63 b33 b9 b540 b373 (neg2 b84)
  have b7 : v 7 := u10x1 (d14247 v h) b101 (neg2 b1) b8 (neg2 b3) b217 (neg2 b72) (neg2 b57) b80 b212
  have b13 : ¬ v 13 := u4x1 h.g0.c6 (neg2 b1) (neg2 b3) (neg2 b14)
  have b11 : ¬ v 11 := u4x1 h.g0.c48 (neg2 b7) (neg2 b20) (neg2 b22)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b179 : v 179 := u6x2 (d9832 v h) b79 (neg2 b57) b177 b5 b178
  have b15 : v 15 := u2x1 h.g10.c931 (neg2 b179)
  have b24 : ¬ v 24 := u4x3 h.g0.c50 (neg2 b7) (neg2 b15) (neg2 b20)
  have b323 : ¬ v 323 := u9x1 (d10541 v h) b17 b33 (neg2 b102) (neg2 b93) b612 b24 b575 b576
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b542 : v 542 := u8x3 (d10985 v h) (neg2 b381) b11 (neg2 b84) b13 b540 b375 b373
  have b299 : ¬ v 299 := u5x3 (d10590 v h) b9 b375 b373 (neg2 b379)
  have b347 : ¬ v 347 := u3x1 h.g31.c2699 (neg2 b542) b9
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  exact u4x4 (d10119 v h) b347 b509 b508 b507

theorem d14978 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 5 ∨ v 101 ∨ v 63 ∨ v 243 ∨ ¬ v 27 ∨ v 8 ∨ v 373 ∨ ¬ v 476 ∨ v 33 ∨ v 138 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b218 : v 218 := u6x2 (d9860 v h) b80 (neg2 b72) b219 b8 b217
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b1 : v 1 := u16x5 (d14470 v h) b7 (neg2 b14) b63 b243 (neg2 b5) b373 (neg2 b27) b80 (neg2 b62) b544 (neg2 b57) b33 b8 b138 (neg2 b69)
  exact u10x10 (d14247 v h) b101 b7 (neg2 b1) b8 (neg2 b3) b217 (neg2 b72) (neg2 b57) b80 b212

theorem d14980 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 7 ∨ ¬ v 5 ∨ v 576 ∨ v 29 ∨ v 36 ∨ v 373 ∨ ¬ v 20 ∨ ¬ v 62 ∨ v 33 ∨ v 138 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b263 : ¬ v 263 := u2x0 h.g14.c1244 b95
  have b612 : ¬ v 612 := u3x0 h.g39.c3440 (neg2 b62) b36
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b27 : v 27 := u4x2 (d8494 v h) (neg2 b62) b36 b172
  have b276 : ¬ v 276 := u2x0 h.g14.c1293 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b262 : ¬ v 262 := u2x0 h.g14.c1241 b88
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b32 : ¬ v 32 := u4x3 h.g0.c74 (neg2 b5) (neg2 b15) (neg2 b27)
  have b24 : ¬ v 24 := u4x3 h.g0.c50 (neg2 b7) (neg2 b15) (neg2 b20)
  have b264 : ¬ v 264 := u2x0 h.g14.c1249 b32
  have b323 : ¬ v 323 := u9x1 (d10541 v h) b17 b33 (neg2 b102) (neg2 b93) b612 b24 b575 b576
  have b81 : v 81 := u6x0 (d9893 v h) (neg2 b74) b264 b262 b29 b263
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b277 : ¬ v 277 := u3x0 h.g15.c1310 (neg2 b81) b33
  have b374 : v 374 := u4x1 (d10300 v h) (neg2 b81) b375 b373
  have b275 : ¬ v 275 := u8x0 (d12104 v h) (neg2 b2) (neg2 b137) b279 (neg2 b69) b280 b276 b277
  exact u2x2 h.g23.c2056 (neg2 b374) b275

theorem d14981 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 8 ∨ ¬ v 21 ∨ v 25 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b36 : ¬ v 36 := u9x0 (d14968 v h) b8 (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b228 : v 228 := u6x5 (d9868 v h) b80 (neg2 b75) b36 b229 b227
  have b39 : v 39 := u2x1 h.g12.c1108 (neg2 b228)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b444 : v 444 := u5x3 (d7213 v h) (neg2 b476) b443 (neg2 b208) (neg2 b173)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b612 : ¬ v 612 := u3x0 h.g39.c3440 (neg2 b62) b36
  have b508 : ¬ v 508 := u3x0 h.g29.c2556 (neg2 b62) b36
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b27 : v 27 := u4x2 (d8494 v h) (neg2 b62) b36 b172
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b348 : ¬ v 348 := u2x0 h.g21.c1845 (neg2 b62)
  have b300 : ¬ v 300 := u2x0 h.g17.c1473 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b29 : ¬ v 29 := u10x0 (d14976 v h) b4 b8 (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b63 : ¬ v 63 := u3x1 h.g27.c2430 (neg2 b476) b29
  have b101 : ¬ v 101 := u4x0 (d10462 v h) b29 b243 b242
  have b351 : ¬ v 351 := u3x0 h.g21.c1875 (neg2 b94) b29
  have b303 : ¬ v 303 := u3x0 h.g17.c1503 (neg2 b94) b29
  have b10 : v 10 := u9x1 (d14484 v h) b63 b4 (neg2 b62) b544 b507 b8 (neg2 b85) b60
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b218 : v 218 := u6x2 (d9860 v h) b80 (neg2 b72) b219 b8 b217
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b23 : ¬ v 23 := u4x3 h.g2.c192 (neg2 b10) (neg2 b14) (neg2 b21)
  have b9 : ¬ v 9 := u8x0 (d14926 v h) (neg2 b14) b214 (neg2 b10) (neg2 b21) (neg2 b20) (neg2 b476) b212
  have b37 : ¬ v 37 := u4x2 h.g3.c248 (neg2 b10) (neg2 b14) (neg2 b39)
  have b65 : ¬ v 65 := u3x1 h.g26.c2306 (neg2 b444) b23
  have b98 : ¬ v 98 := u5x0 (d10004 v h) b9 b243 b242 b241
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  have b576 : ¬ v 576 := u2x0 h.g35.c3056 b65
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b58 : ¬ v 58 := u10x0 (d14923 v h) b9 b352 b304 b303 b351 b508 (neg2 b62) b507 (neg2 b84)
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b5 : v 5 := u19x0 (d14977 v h) (neg2 b22) b576 (neg2 b381) b9 b101 b63 (neg2 b102) b79 (neg2 b61) b612 b508 b8 b373 (neg2 b20) (neg2 b476) b33 (neg2 b85) (neg2 b69)
  have b7 : v 7 := u12x0 (d14978 v h) (neg2 b5) b101 b63 b243 (neg2 b27) b8 b373 (neg2 b476) b33 b138 (neg2 b69)
  have b15 : ¬ v 15 := u12x0 (d14980 v h) (neg2 b7) (neg2 b5) b576 b29 b36 b373 (neg2 b20) (neg2 b62) b33 b138 (neg2 b69)
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b81 : v 81 := u6x0 (d9880 v h) (neg2 b57) b248 b249 b9 b247
  have b301 : ¬ v 301 := u3x0 h.g17.c1490 (neg2 b81) b37
  have b349 : ¬ v 349 := u3x0 h.g21.c1862 (neg2 b81) b37
  have b299 : ¬ v 299 := u7x2 (d10036 v h) b9 (neg2 b84) b301 b300 b303 b304
  have b347 : ¬ v 347 := u7x3 (d10092 v h) b9 (neg2 b84) b352 b349 b351 b348
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  exact u4x4 (d10119 v h) b347 b509 b508 b507

theorem d14982 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 8 ∨ ¬ v 21 ∨ v 25 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b36 : ¬ v 36 := u9x0 (d14968 v h) b8 (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b4 : v 4 := u9x0 (d14981 v h) b8 (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b58 : ¬ v 58 := u8x1 (d14220 v h) b1 b328 b280 b279 b327 (neg2 b62) (neg2 b84)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b228 : v 228 := u6x5 (d9868 v h) b80 (neg2 b75) b36 b229 b227
  have b39 : v 39 := u2x1 h.g12.c1108 (neg2 b228)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b118 : ¬ v 118 := u2x0 h.g8.c679 (neg2 b94)
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b444 : v 444 := u5x3 (d7213 v h) (neg2 b476) b443 (neg2 b208) (neg2 b173)
  have b612 : ¬ v 612 := u3x0 h.g39.c3440 (neg2 b62) b36
  have b508 : ¬ v 508 := u3x0 h.g29.c2556 (neg2 b62) b36
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b64 : ¬ v 64 := u5x0 (d14913 v h) (neg2 b29) (neg2 b444) (neg2 b21) (neg2 b476)
  have b98 : v 98 := u8x0 (d14973 v h) b58 (neg2 b29) b118 (neg2 b21) b25 (neg2 b62) (neg2 b69)
  have b380 : v 380 := u2x0 h.g30.c2653 b64
  have b214 : ¬ v 214 := u2x0 h.g12.c1068 (neg2 b98)
  have b9 : v 9 := u5x1 (d10004 v h) (neg2 b98) b243 b242 b241
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b10 : ¬ v 10 := u4x3 h.g0.c10 (neg2 b2) (neg2 b9) (neg2 b4)
  have b213 : v 213 := u6x3 (d9856 v h) b80 (neg2 b57) b7 b212 b214
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b34 : ¬ v 34 := u4x2 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b39)
  have b37 : ¬ v 37 := u4x2 h.g1.c108 (neg2 b9) (neg2 b13) (neg2 b39)
  have b378 : v 378 := u14x0 (d14938 v h) b149 b328 b280 b253 b248 b10 (neg2 b380) (neg2 b4) (neg2 b21) b59 (neg2 b62) b18 (neg2 b69)
  exact u11x11 (d12208 v h) b373 (neg2 b378) b7 (neg2 b137) b37 b33 b612 b508 b34 (neg2 b102) (neg2 b69)

theorem d14983 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 21 ∨ v 25 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b324 : ¬ v 324 := u2x0 h.g19.c1665 (neg2 b62)
  have b276 : ¬ v 276 := u2x0 h.g14.c1293 (neg2 b62)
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
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b36 : ¬ v 36 := u9x0 (d14968 v h) b8 (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b27 : v 27 := u4x2 (d8494 v h) (neg2 b62) b36 b172
  have b444 : v 444 := u5x3 (d7213 v h) (neg2 b476) b443 (neg2 b208) (neg2 b173)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b4 : v 4 := u9x0 (d14981 v h) b8 (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b29 : ¬ v 29 := u9x0 (d14982 v h) b8 (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b63 : ¬ v 63 := u3x1 h.g27.c2430 (neg2 b476) b29
  have b101 : ¬ v 101 := u4x0 (d10462 v h) b29 b243 b242
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b7 : v 7 := u8x1 (d14808 v h) b101 (neg2 b4) b8 (neg2 b476) b217 (neg2 b2) b212
  have b218 : v 218 := u6x2 (d9860 v h) b80 (neg2 b72) b219 b8 b217
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b540 : v 540 := u7x3 (d13534 v h) b63 b33 b9 b373 b1 (neg2 b84)
  have b13 : ¬ v 13 := u4x1 h.g0.c12 (neg2 b2) (neg2 b4) (neg2 b14)
  have b64 : v 64 := u2x1 h.g31.c2677 (neg2 b540)
  have b5 : v 5 := u3x2 h.g31.c2681 (neg2 b540) (neg2 b61)
  have b65 : ¬ v 65 := u3x1 h.g31.c2684 (neg2 b540) b13
  have b30 : v 30 := u3x2 h.g28.c2431 (neg2 b476) (neg2 b64)
  have b11 : ¬ v 11 := u4x1 h.g0.c72 (neg2 b5) (neg2 b27) (neg2 b30)
  have b576 : ¬ v 576 := u2x0 h.g35.c3056 b65
  have b15 : ¬ v 15 := u12x0 (d14980 v h) (neg2 b7) (neg2 b5) b576 b29 b36 b373 (neg2 b20) (neg2 b62) b33 b138 (neg2 b69)
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b81 : v 81 := u6x0 (d9880 v h) (neg2 b57) b248 b249 b9 b247
  have b380 : v 380 := u2x0 h.g30.c2658 (neg2 b81)
  have b325 : ¬ v 325 := u3x0 h.g19.c1682 (neg2 b81) b33
  have b277 : ¬ v 277 := u3x0 h.g15.c1310 (neg2 b81) b33
  have b323 : ¬ v 323 := u7x0 (d12103 v h) (neg2 b137) b327 (neg2 b69) b328 b324 b325
  have b275 : ¬ v 275 := u8x0 (d12104 v h) (neg2 b2) (neg2 b137) b279 (neg2 b69) b280 b276 b277
  have b402 : ¬ v 402 := u2x0 h.g24.c2123 b323
  have b401 : ¬ v 401 := u2x0 h.g24.c2120 b275
  exact u5x5 (d9722 v h) b59 (neg2 b380) b11 b401 b402

theorem d14984 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ ¬ v 13 ∨ v 254 ∨ v 58 ∨ v 9 ∨ ¬ v 243 ∨ ¬ v 29 ∨ v 4 ∨ ¬ v 21 ∨ v 25 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b254 : ¬ v 254 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b243 : v 243 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b8 : v 8 := u8x0 (d14983 v h) (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b36 : v 36 := u3x0 (d10756 v h) (neg2 b95) (neg2 b173)
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b6 : ¬ v 6 := u4x0 h.g2.c238 (neg2 b8) (neg2 b35) (neg2 b36)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u4x1 (d10312 v h) (neg2 b243) b207 b206
  have b444 : v 444 := u5x3 (d7213 v h) (neg2 b476) b443 (neg2 b208) (neg2 b173)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b544 : ¬ v 544 := u3x0 h.g31.c2722 (neg2 b61) b6
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b283 : ¬ v 283 := u7x0 (d8814 v h) b10 b4 b136 (neg2 b29) (neg2 b61) b6
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b91 : ¬ v 91 := u3x1 (d14542 v h) (neg2 b243) (neg2 b173)
  have b92 : ¬ v 92 := u3x1 h.g13.c1183 (neg2 b243) b10
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b543 : ¬ v 543 := u3x0 h.g31.c2712 (neg2 b376) b4
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b508 : v 508 := u13x3 (d14911 v h) (neg2 b243) b9 (neg2 b35) b58 (neg2 b63) (neg2 b27) (neg2 b61) b37 b25 (neg2 b62) b33 (neg2 b69)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b378 : v 378 := u14x1 (d14892 v h) (neg2 b508) b283 b92 (neg2 b29) b4 (neg2 b61) (neg2 b36) (neg2 b21) b373 (neg2 b20) (neg2 b476) b18 (neg2 b69)
  have b253 : v 253 := u6x5 (d9884 v h) b81 (neg2 b72) b254 b10 b252
  have b14 : v 14 := u2x1 h.g14.c1218 (neg2 b253)
  have b7 : ¬ v 7 := u4x0 h.g0.c21 (neg2 b13) (neg2 b8) (neg2 b14)
  exact u22x22 (d14901 v h) b7 (neg2 b13) b9 (neg2 b14) b91 (neg2 b95) (neg2 b94) (neg2 b35) (neg2 b508) (neg2 b378) (neg2 b63) b543 (neg2 b444) b37 b544 (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b138 (neg2 b69)

theorem d14985 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ v 254 ∨ v 58 ∨ v 9 ∨ ¬ v 243 ∨ ¬ v 29 ∨ v 4 ∨ ¬ v 21 ∨ v 25 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b254 : ¬ v 254 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b243 : v 243 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b91 : ¬ v 91 := u3x1 (d14542 v h) (neg2 b243) (neg2 b173)
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b98 : v 98 := u8x0 (d14973 v h) b58 (neg2 b29) b118 (neg2 b21) b25 (neg2 b62) (neg2 b69)
  have b304 : ¬ v 304 := u3x0 h.g17.c1507 (neg2 b98) b9
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u4x1 (d10312 v h) (neg2 b243) b207 b206
  have b444 : v 444 := u5x3 (d7213 v h) (neg2 b476) b443 (neg2 b208) (neg2 b173)
  have b64 : ¬ v 64 := u5x0 (d14913 v h) (neg2 b29) (neg2 b444) (neg2 b21) (neg2 b476)
  have b540 : ¬ v 540 := u2x0 h.g31.c2677 b64
  have b8 : v 8 := u8x0 (d14983 v h) (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b36 : v 36 := u3x0 (d10756 v h) (neg2 b95) (neg2 b173)
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b6 : ¬ v 6 := u4x0 h.g2.c238 (neg2 b8) (neg2 b35) (neg2 b36)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b544 : ¬ v 544 := u3x0 h.g31.c2722 (neg2 b61) b6
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b96 : ¬ v 96 := u5x0 (d11647 v h) (neg2 b208) (neg2 b243) (neg2 b20) (neg2 b21)
  have b303 : ¬ v 303 := u2x0 h.g17.c1499 b96
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b300 : ¬ v 300 := u2x0 h.g17.c1473 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b63 : ¬ v 63 := u15x0 (d14984 v h) (neg2 b13) b254 b58 b9 (neg2 b243) (neg2 b29) b4 (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b1 : v 1 := u7x5 (d13534 v h) b63 b33 b9 b540 b373 (neg2 b84)
  have b347 : ¬ v 347 := u9x0 (d13386 v h) (neg2 b379) b10 b9 b373 b544 b4 (neg2 b137) (neg2 b69)
  have b14 : ¬ v 14 := u4x3 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3)
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b81 : v 81 := u6x0 (d9884 v h) (neg2 b72) b254 b10 b252 b253
  have b301 : v 301 := u7x3 (d10037 v h) b10 (neg2 b85) (neg2 b299) b300 b303 b304
  exact u3x3 h.g17.c1490 (neg2 b301) (neg2 b81) b37

theorem d14986 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ ¬ v 98 ∨ v 79 ∨ ¬ v 36 ∨ ¬ v 35 ∨ ¬ v 476 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b98 : v 98 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b214 : ¬ v 214 := u2x0 h.g12.c1068 (neg2 b98)
  have b179 : ¬ v 179 := u2x0 h.g10.c930 (neg2 b98)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b5 : v 5 := u6x4 (d9832 v h) b79 (neg2 b57) b179 b177 b178
  have b7 : v 7 := u6x2 (d9856 v h) b80 (neg2 b57) b213 b212 b214
  exact u4x4 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b35) (neg2 b36)

theorem d14987 (v : Nat → Prop) (h : Inputs v) : ¬ v 254 ∨ v 576 ∨ v 544 ∨ ¬ v 94 ∨ ¬ v 36 ∨ ¬ v 35 ∨ v 158 ∨ v 92 ∨ ¬ v 29 ∨ v 4 ∨ ¬ v 21 ∨ v 579 ∨ ¬ v 20 ∨ ¬ v 62 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b254 : v 254 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inl z))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b580 : ¬ v 580 := u3x0 h.g35.c3102 (neg2 b62) b28
  have b330 : ¬ v 330 := u2x0 h.g19.c1710 (neg2 b62)
  have b282 : ¬ v 282 := u2x0 h.g15.c1338 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b99 : ¬ v 99 := u2x1 h.g14.c1220 (neg2 b254)
  have b102 : v 102 := u2x1 h.g14.c1219 (neg2 b254)
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b78 : v 78 := u14x1 (d14611 v h) b99 (neg2 b75) (neg2 b74) (neg2 b73) (neg2 b35) (neg2 b29) (neg2 b36) (neg2 b27) (neg2 b21) b18 (neg2 b20) b92 b148
  have b34 : v 34 := u16x0 (d14243 v h) b158 b4 (neg2 b36) (neg2 b102) b149 (neg2 b85) b333 b285 b18 (neg2 b20) b330 b282 (neg2 b75) (neg2 b73) b148
  have b411 : ¬ v 411 := u2x0 h.g24.c2160 (neg2 b78)
  have b26 : ¬ v 26 := u4x0 h.g5.c428 (neg2 b27) (neg2 b34) (neg2 b35)
  exact u12x12 (d14900 v h) b26 (neg2 b94) b411 b576 b580 (neg2 b29) b4 b544 (neg2 b21) b579 b18 (neg2 b69)

theorem d14988 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 9 ∨ ¬ v 243 ∨ ¬ v 29 ∨ v 4 ∨ ¬ v 21 ∨ v 25 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : ¬ v 58 := fun z => rejected (Or.inl z)
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inl z))
  have b243 : v 243 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b579 : ¬ v 579 := u2x0 (d8417 v h) b25
  have b8 : v 8 := u8x0 (d14983 v h) (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  have b92 : ¬ v 92 := u3x1 h.g13.c1183 (neg2 b243) b10
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b158 : ¬ v 158 := u2x0 h.g9.c831 (neg2 b95)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b36 : v 36 := u3x0 (d10756 v h) (neg2 b95) (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u4x1 (d10312 v h) (neg2 b243) b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b6 : ¬ v 6 := u4x0 h.g2.c238 (neg2 b8) (neg2 b35) (neg2 b36)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b444 : v 444 := u5x3 (d7213 v h) (neg2 b476) b443 (neg2 b208) (neg2 b173)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b544 : ¬ v 544 := u3x0 h.g31.c2722 (neg2 b61) b6
  have b19 : ¬ v 19 := u3x1 (d11414 v h) (neg2 b243) (neg2 b173)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b254 : ¬ v 254 := u16x0 (d14987 v h) b576 b544 (neg2 b94) (neg2 b36) (neg2 b35) b158 b92 (neg2 b29) b4 (neg2 b21) b579 (neg2 b20) (neg2 b62) b18 (neg2 b69)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b91 : ¬ v 91 := u3x1 (d14542 v h) (neg2 b243) (neg2 b173)
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b98 : v 98 := u8x0 (d14973 v h) b58 (neg2 b29) b118 (neg2 b21) b25 (neg2 b62) (neg2 b69)
  have b13 : ¬ v 13 := u14x0 (d14985 v h) b254 b58 b9 (neg2 b243) (neg2 b29) b4 (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  exact u7x7 (d14986 v h) b13 (neg2 b98) b79 (neg2 b36) (neg2 b35) (neg2 b476) (neg2 b84)

theorem d14989 (v : Nat → Prop) (h : Inputs v) : v 281 ∨ ¬ v 58 ∨ ¬ v 27 ∨ v 6 ∨ ¬ v 29 ∨ v 10 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b281 : ¬ v 281 := fun z => rejected (Or.inl z)
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b421 : ¬ v 421 := u2x0 h.g25.c2213 b281
  have b429 : ¬ v 429 := u2x0 h.g25.c2235 b281
  have b422 : v 422 := u5x3 (d9904 v h) b60 (neg2 b377) b6 b421
  have b430 : v 430 := u5x3 (d9912 v h) b60 (neg2 b379) b10 b429
  have b51 : v 51 := u2x1 h.g25.c2218 (neg2 b422)
  have b53 : v 53 := u2x1 h.g25.c2240 (neg2 b430)
  exact u4x4 h.g5.c491 (neg2 b27) (neg2 b29) (neg2 b51) (neg2 b53)

theorem d14990 (v : Nat → Prop) (h : Inputs v) : v 9 ∨ ¬ v 243 ∨ ¬ v 29 ∨ v 4 ∨ ¬ v 21 ∨ v 25 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : ¬ v 9 := fun z => rejected (Or.inl z)
  have b243 : v 243 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b19 : ¬ v 19 := u3x1 (d11414 v h) (neg2 b243) (neg2 b173)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u4x1 (d10312 v h) (neg2 b243) b207 b206
  have b444 : v 444 := u5x3 (d7213 v h) (neg2 b476) b443 (neg2 b208) (neg2 b173)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b8 : v 8 := u8x0 (d14983 v h) (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b36 : v 36 := u3x0 (d10756 v h) (neg2 b95) (neg2 b173)
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b6 : ¬ v 6 := u4x0 h.g2.c238 (neg2 b8) (neg2 b35) (neg2 b36)
  have b544 : ¬ v 544 := u3x0 h.g31.c2722 (neg2 b61) b6
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b580 : ¬ v 580 := u3x0 h.g35.c3102 (neg2 b62) b28
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b579 : ¬ v 579 := u2x0 (d8417 v h) b25
  have b583 : ¬ v 583 := u2x0 (d8439 v h) b33
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b58 : v 58 := u12x0 (d14988 v h) b9 (neg2 b243) (neg2 b29) b4 (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b26 : v 26 := u12x0 (d14900 v h) (neg2 b94) b411 b576 b580 (neg2 b29) b4 b544 (neg2 b21) b579 b18 (neg2 b69)
  have b347 : ¬ v 347 := u9x0 (d13386 v h) (neg2 b379) b10 b9 b373 b544 b4 (neg2 b137) (neg2 b69)
  have b34 : ¬ v 34 := u4x2 h.g5.c428 (neg2 b26) (neg2 b27) (neg2 b35)
  have b518 : ¬ v 518 := u2x0 h.g30.c2594 b347
  have b281 : v 281 := u7x0 (d14989 v h) (neg2 b58) (neg2 b27) b6 (neg2 b29) b10 b60
  have b517 : ¬ v 517 := u2x0 h.g29.c2592 (neg2 b281)
  have b584 : v 584 := u12x4 (d14915 v h) (neg2 b281) b34 (neg2 b95) b576 b4 (neg2 b36) b544 (neg2 b20) b583 b18 (neg2 b69)
  have b63 : v 63 := u5x0 (d9976 v h) (neg2 b376) b34 b517 b518
  exact u3x3 h.g36.c3144 (neg2 b584) (neg2 b63) b37

theorem d14991 (v : Nat → Prop) (h : Inputs v) : ¬ v 243 ∨ ¬ v 29 ∨ v 4 ∨ ¬ v 21 ∨ v 25 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b243 : v 243 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b580 : ¬ v 580 := u3x0 h.g35.c3102 (neg2 b62) b28
  have b8 : v 8 := u8x0 (d14983 v h) (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b579 : ¬ v 579 := u2x0 (d8417 v h) b25
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b208 : v 208 := u4x1 (d10312 v h) (neg2 b243) b207 b206
  have b19 : ¬ v 19 := u3x1 (d11414 v h) (neg2 b243) (neg2 b173)
  have b92 : ¬ v 92 := u3x1 h.g13.c1183 (neg2 b243) b10
  have b91 : ¬ v 91 := u3x1 (d14542 v h) (neg2 b243) (neg2 b173)
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b36 : v 36 := u3x0 (d10756 v h) (neg2 b95) (neg2 b173)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b444 : v 444 := u5x3 (d7213 v h) (neg2 b476) b443 (neg2 b208) (neg2 b173)
  have b6 : ¬ v 6 := u4x0 h.g2.c238 (neg2 b8) (neg2 b35) (neg2 b36)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b544 : ¬ v 544 := u3x0 h.g31.c2722 (neg2 b61) b6
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b9 : v 9 := u11x0 (d14990 v h) (neg2 b243) (neg2 b29) b4 (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b411 : v 411 := u12x2 (d14900 v h) b26 (neg2 b94) b576 b580 (neg2 b29) b4 b544 (neg2 b21) b579 b18 (neg2 b69)
  have b375 : ¬ v 375 := u4x2 h.g40.c3561 (neg2 b69) (neg2 b137) (neg2 b411)
  have b374 : ¬ v 374 := u4x2 h.g40.c3560 (neg2 b69) (neg2 b137) (neg2 b411)
  have b378 : ¬ v 378 := u5x2 (d14092 v h) (neg2 b411) b7 (neg2 b137) (neg2 b69)
  have b508 : ¬ v 508 := u7x0 (d14473 v h) b374 b375 (neg2 b411) b373 (neg2 b476) (neg2 b61)
  exact u16x16 (d14476 v h) b18 (neg2 b36) b91 (neg2 b29) b10 (neg2 b21) b508 b378 (neg2 b411) (neg2 b27) (neg2 b61) b33 (neg2 b20) b25 b92 (neg2 b69)

theorem d14992 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ ¬ v 36 ∨ v 98 ∨ ¬ v 29 ∨ v 4 ∨ ¬ v 21 ∨ v 25 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : ¬ v 58 := fun z => rejected (Or.inl z)
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b98 : ¬ v 98 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b243 : ¬ v 243 := u10x0 (d14991 v h) (neg2 b29) b4 (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b8 : v 8 := u8x0 (d14983 v h) (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b330 : ¬ v 330 := u2x0 h.g19.c1710 (neg2 b62)
  have b282 : ¬ v 282 := u2x0 h.g15.c1338 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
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
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b70 : ¬ v 70 := u2x0 (d9094 v h) b17
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b118 : v 118 := u8x3 (d14973 v h) b98 b58 (neg2 b29) (neg2 b21) b25 (neg2 b62) (neg2 b69)
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b94 : ¬ v 94 := u2x1 h.g8.c679 (neg2 b118)
  have b91 : v 91 := u2x1 h.g7.c678 (neg2 b118)
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b5 : v 5 := u3x2 h.g10.c906 (neg2 b173) (neg2 b91)
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b27 : v 27 := u6x1 (d6855 v h) b10 (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  have b78 : ¬ v 78 := u9x1 (d14246 v h) (neg2 b101) b26 b4 (neg2 b85) b333 b285 b330 b282
  have b123 : v 123 := u6x4 (d9796 v h) b58 (neg2 b75) b124 b33 b122
  have b153 : v 153 := u10x7 (d13384 v h) b99 b78 b18 b26 (neg2 b21) b148 (neg2 b29) (neg2 b74) (neg2 b73)
  have b95 : ¬ v 95 := u2x1 h.g8.c693 (neg2 b123)
  have b92 : v 92 := u2x1 h.g9.c816 (neg2 b153)
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b81 : ¬ v 81 := u10x2 (d10540 v h) b7 b280 (neg2 b62) b1 b70 b328 b279 b33 b327
  have b214 : v 214 := u6x5 (d9856 v h) b80 (neg2 b57) b7 b213 b212
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  exact u4x4 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6) (neg2 b16)

theorem d14993 (v : Nat → Prop) (h : Inputs v) : v 544 ∨ v 508 ∨ ¬ v 379 ∨ v 9 ∨ v 4 ∨ v 10 ∨ v 373 ∨ v 507 ∨ ¬ v 137 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b544 : ¬ v 544 := fun z => rejected (Or.inl z)
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inl z))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b543 : ¬ v 543 := u3x0 h.g31.c2712 (neg2 b376) b4
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b347 : ¬ v 347 := u9x0 (d13386 v h) (neg2 b379) b10 b9 b373 b544 b4 (neg2 b137) (neg2 b69)
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b429 : ¬ v 429 := u2x0 h.g25.c2236 (neg2 b299)
  have b546 : v 546 := u6x2 (d10139 v h) b10 (neg2 b299) b544 b543 (neg2 b85)
  have b430 : v 430 := u5x3 (d9912 v h) b60 (neg2 b379) b10 b429
  have b329 : ¬ v 329 := u3x1 h.g31.c2737 (neg2 b546) b4
  exact u2x2 h.g25.c2238 (neg2 b430) b329

theorem d14994 (v : Nat → Prop) (h : Inputs v) : ¬ v 544 ∨ v 149 ∨ ¬ v 29 ∨ ¬ v 21 ∨ ¬ v 476 ∨ v 18 ∨ v 148 := by
  apply Classical.byContradiction
  intro rejected
  have b544 : v 544 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b148 : ¬ v 148 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b78 : ¬ v 78 := u2x1 h.g31.c2719 (neg2 b544)
  have b30 : v 30 := u3x2 h.g28.c2431 (neg2 b476) (neg2 b64)
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  have b22 : ¬ v 22 := u4x1 h.g4.c331 (neg2 b21) (neg2 b29) (neg2 b30)
  exact u2x2 h.g9.c801 (neg2 b147) b22

theorem d14995 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ v 9 ∨ ¬ v 29 ∨ v 4 ∨ ¬ v 21 ∨ v 25 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b243 : ¬ v 243 := u10x0 (d14991 v h) (neg2 b29) b4 (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b98 : ¬ v 98 := u5x0 (d10004 v h) b9 b243 b242 b241
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b8 : v 8 := u8x0 (d14983 v h) (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b544 : ¬ v 544 := u7x0 (d14994 v h) b149 (neg2 b29) (neg2 b21) (neg2 b476) b18 b148
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b58 : v 58 := u12x0 (d14992 v h) (neg2 b36) b98 (neg2 b29) b4 (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b1 : v 1 := u8x0 (d14220 v h) (neg2 b58) b328 b280 b279 b327 (neg2 b62) (neg2 b84)
  have b508 : v 508 := u10x1 (d14993 v h) b544 (neg2 b379) b9 b4 b10 b373 b507 (neg2 b137) (neg2 b69)
  have b7 : ¬ v 7 := u4x1 h.g0.c3 (neg2 b1) (neg2 b3) (neg2 b8)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  exact u10x10 (d14595 v h) (neg2 b379) (neg2 b378) (neg2 b63) b9 b37 (neg2 b21) b7 b59 b33 (neg2 b20)

theorem d14996 (v : Nat → Prop) (h : Inputs v) : v 9 ∨ ¬ v 29 ∨ v 4 ∨ ¬ v 21 ∨ v 25 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : ¬ v 9 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b8 : v 8 := u8x0 (d14983 v h) (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b243 : ¬ v 243 := u10x0 (d14991 v h) (neg2 b29) b4 (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b544 : ¬ v 544 := u7x0 (d14994 v h) b149 (neg2 b29) (neg2 b21) (neg2 b476) b18 b148
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b98 : ¬ v 98 := u5x0 (d10004 v h) b9 b243 b242 b241
  have b36 : ¬ v 36 := u11x0 (d14995 v h) b9 (neg2 b29) b4 (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b508 : ¬ v 508 := u3x0 h.g29.c2556 (neg2 b62) b36
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b379 : ¬ v 379 := u10x2 (d14993 v h) b544 b508 b9 b4 b10 b373 b507 (neg2 b137) (neg2 b69)
  have b118 : ¬ v 118 := u2x0 h.g8.c679 (neg2 b94)
  have b58 : ¬ v 58 := u2x1 h.g29.c2528 b379
  exact u8x8 (d14973 v h) b98 b58 (neg2 b29) b118 (neg2 b21) b25 (neg2 b62) (neg2 b69)

theorem d14997 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ ¬ v 36 ∨ ¬ v 29 ∨ v 4 ∨ ¬ v 21 ∨ v 25 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : ¬ v 58 := fun z => rejected (Or.inl z)
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b8 : v 8 := u8x0 (d14983 v h) (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b9 : v 9 := u10x0 (d14996 v h) (neg2 b29) b4 (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b5 : ¬ v 5 := u5x3 (d6091 v h) (neg2 b9) (neg2 b8) (neg2 b2) (neg2 b3)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b243 : ¬ v 243 := u10x0 (d14991 v h) (neg2 b29) b4 (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b544 : ¬ v 544 := u7x0 (d14994 v h) b149 (neg2 b29) (neg2 b21) (neg2 b476) b18 b148
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b580 : ¬ v 580 := u3x0 h.g35.c3102 (neg2 b62) b28
  have b579 : ¬ v 579 := u2x0 (d8417 v h) b25
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b98 : v 98 := u8x0 (d14973 v h) b58 (neg2 b29) b118 (neg2 b21) b25 (neg2 b62) (neg2 b69)
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b208 : v 208 := u5x2 (d10323 v h) (neg2 b98) b7 b207 b206
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b444 : v 444 := u5x3 (d7213 v h) (neg2 b476) b443 (neg2 b208) (neg2 b173)
  have b22 : ¬ v 22 := u4x1 h.g4.c356 (neg2 b20) (neg2 b36) (neg2 b38)
  have b12 : ¬ v 12 := u4x1 h.g3.c244 (neg2 b8) (neg2 b36) (neg2 b38)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b411 : ¬ v 411 := u5x0 (d9490 v h) b12 b18 b149 b147
  exact u12x12 (d14900 v h) b26 (neg2 b94) b411 b576 b580 (neg2 b29) b4 b544 (neg2 b21) b579 b18 (neg2 b69)

theorem d14998 (v : Nat → Prop) (h : Inputs v) : v 94 ∨ ¬ v 1 ∨ ¬ v 36 ∨ v 123 ∨ v 26 ∨ v 7 ∨ v 124 ∨ v 99 ∨ ¬ v 29 ∨ v 4 ∨ v 10 ∨ ¬ v 21 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : ¬ v 94 := fun z => rejected (Or.inl z)
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b99 : ¬ v 99 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b330 : ¬ v 330 := u2x0 h.g19.c1710 (neg2 b62)
  have b282 : ¬ v 282 := u2x0 h.g15.c1338 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b214 : v 214 := u6x5 (d9856 v h) b80 (neg2 b57) b7 b213 b212
  have b78 : ¬ v 78 := u9x1 (d14246 v h) (neg2 b101) b26 b4 (neg2 b85) b333 b285 b330 b282
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  have b153 : v 153 := u10x7 (d13384 v h) b99 b78 b18 b26 (neg2 b21) b148 (neg2 b29) (neg2 b74) (neg2 b73)
  have b16 : ¬ v 16 := u4x3 h.g0.c7 (neg2 b1) (neg2 b15) (neg2 b3)
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b92 : v 92 := u2x1 h.g9.c816 (neg2 b153)
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b81 : v 81 := u6x0 (d9884 v h) (neg2 b72) b254 b10 b252 b253
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  exact u6x6 (d9797 v h) (neg2 b81) (neg2 b75) b124 b33 b123 b122

theorem d14999 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 29 ∨ v 4 ∨ ¬ v 21 ∨ v 25 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b8 : v 8 := u8x0 (d14983 v h) (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b9 : v 9 := u10x0 (d14996 v h) (neg2 b29) b4 (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b5 : ¬ v 5 := u5x3 (d6091 v h) (neg2 b9) (neg2 b8) (neg2 b2) (neg2 b3)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b243 : ¬ v 243 := u10x0 (d14991 v h) (neg2 b29) b4 (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b544 : ¬ v 544 := u7x0 (d14994 v h) b149 (neg2 b29) (neg2 b21) (neg2 b476) b18 b148
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b580 : ¬ v 580 := u3x0 h.g35.c3102 (neg2 b62) b28
  have b579 : ¬ v 579 := u2x0 (d8417 v h) b25
  have b330 : ¬ v 330 := u2x0 h.g19.c1710 (neg2 b62)
  have b282 : ¬ v 282 := u2x0 h.g15.c1338 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b58 : v 58 := u11x0 (d14997 v h) (neg2 b36) (neg2 b29) b4 (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b1 : v 1 := u8x0 (d14220 v h) (neg2 b58) b328 b280 b279 b327 (neg2 b62) (neg2 b84)
  have b94 : v 94 := u17x0 (d14998 v h) (neg2 b1) (neg2 b36) b123 b26 b7 b124 b99 (neg2 b29) b4 b10 (neg2 b21) (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b153 : ¬ v 153 := u2x0 h.g9.c817 (neg2 b94)
  have b576 : v 576 := u12x3 (d14900 v h) b26 (neg2 b94) b411 b580 (neg2 b29) b4 b544 (neg2 b21) b579 b18 (neg2 b69)
  have b78 : v 78 := u10x1 (d13384 v h) b99 b18 b26 (neg2 b21) b148 (neg2 b29) b153 (neg2 b74) (neg2 b73)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b101 : ¬ v 101 := u9x0 (d14246 v h) (neg2 b78) b26 b4 (neg2 b85) b333 b285 b330 b282
  have b31 : v 31 := u3x2 h.g28.c2432 (neg2 b476) (neg2 b65)
  have b208 : v 208 := u4x1 (d10309 v h) b101 b207 b206
  have b23 : ¬ v 23 := u4x1 h.g4.c332 (neg2 b21) (neg2 b29) (neg2 b31)
  have b444 : v 444 := u5x3 (d7213 v h) (neg2 b476) b443 (neg2 b208) (neg2 b173)
  exact u3x3 h.g26.c2306 (neg2 b444) (neg2 b65) b23

theorem d15000 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 4 ∨ ¬ v 21 ∨ v 25 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b8 : v 8 := u8x0 (d14983 v h) (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  have b579 : ¬ v 579 := u2x0 (d8417 v h) b25
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b580 : ¬ v 580 := u3x0 h.g35.c3102 (neg2 b62) b28
  have b243 : ¬ v 243 := u10x0 (d14991 v h) (neg2 b29) b4 (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b544 : ¬ v 544 := u7x0 (d14994 v h) b149 (neg2 b29) (neg2 b21) (neg2 b476) b18 b148
  have b9 : v 9 := u10x0 (d14996 v h) (neg2 b29) b4 (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b36 : ¬ v 36 := u10x0 (d14999 v h) (neg2 b29) b4 (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b27 : v 27 := u4x2 (d8494 v h) (neg2 b62) b36 b172
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b444 : v 444 := u5x3 (d7213 v h) (neg2 b476) b443 (neg2 b208) (neg2 b173)
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  have b153 : ¬ v 153 := u2x0 h.g9.c817 (neg2 b94)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b78 : v 78 := u10x1 (d13384 v h) b99 b18 b26 (neg2 b21) b148 (neg2 b29) b153 (neg2 b74) (neg2 b73)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b411 : ¬ v 411 := u2x0 h.g24.c2160 (neg2 b78)
  exact u12x12 (d14900 v h) b26 (neg2 b94) b411 b576 b580 (neg2 b29) b4 b544 (neg2 b21) b579 b18 (neg2 b69)

theorem d15001 (v : Nat → Prop) (h : Inputs v) : v 9 ∨ v 37 ∨ ¬ v 36 ∨ v 149 ∨ ¬ v 102 ∨ v 303 ∨ v 351 ∨ ¬ v 444 ∨ v 508 ∨ ¬ v 379 ∨ ¬ v 208 ∨ v 4 ∨ v 10 ∨ v 373 ∨ ¬ v 20 ∨ ¬ v 62 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : ¬ v 9 := fun z => rejected (Or.inl z)
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b303 : ¬ v 303 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b544 : v 544 := u10x0 (d14993 v h) b508 (neg2 b379) b9 b4 b10 b373 b507 (neg2 b137) (neg2 b69)
  have b58 : ¬ v 58 := u10x0 (d14923 v h) b9 b352 b304 b303 b351 b508 (neg2 b62) b507 (neg2 b84)
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b34 : v 34 := u14x6 (d14029 v h) (neg2 b544) (neg2 b73) b37 (neg2 b20) b149 (neg2 b102) b508 (neg2 b36) b10 b411 b18 b507 (neg2 b69)
  have b22 : v 22 := u3x2 h.g26.c2305 (neg2 b444) (neg2 b64)
  have b7 : ¬ v 7 := u4x1 h.g1.c93 (neg2 b2) (neg2 b34) (neg2 b36)
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b91 : ¬ v 91 := u3x1 h.g12.c1044 (neg2 b208) b7
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  exact u6x6 (d9796 v h) b58 (neg2 b75) b124 b33 b123 b122

theorem d15002 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 37 ∨ ¬ v 102 ∨ ¬ v 61 ∨ v 303 ∨ v 351 ∨ v 508 ∨ v 10 ∨ v 507 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b303 : ¬ v 303 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b349 : ¬ v 349 := u3x0 h.g21.c1859 (neg2 b78) b10
  have b301 : ¬ v 301 := u3x0 h.g17.c1487 (neg2 b78) b10
  exact u11x11 (d14503 v h) b37 b303 b351 (neg2 b102) b508 b301 b349 b10 (neg2 b61) b507 (neg2 b85)

theorem d15003 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ v 149 ∨ v 214 ∨ ¬ v 102 ∨ v 303 ∨ v 351 ∨ v 508 ∨ ¬ v 379 ∨ ¬ v 208 ∨ v 4 ∨ ¬ v 8 ∨ ¬ v 21 ∨ v 59 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inl z))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b303 : ¬ v 303 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b444 : v 444 := u5x3 (d7213 v h) (neg2 b476) b443 (neg2 b208) (neg2 b173)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b366 : ¬ v 366 := u2x0 h.g22.c1982 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b9 : v 9 := u19x0 (d15001 v h) b37 (neg2 b36) b149 (neg2 b102) b303 b351 (neg2 b444) b508 (neg2 b379) (neg2 b208) b4 b10 b373 (neg2 b20) (neg2 b62) b33 b18 (neg2 b69)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b91 : ¬ v 91 := u3x1 h.g12.c1044 (neg2 b208) b7
  have b213 : v 213 := u6x3 (d9856 v h) b80 (neg2 b57) b7 b212 b214
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  have b78 : ¬ v 78 := u10x0 (d15002 v h) b37 (neg2 b102) (neg2 b61) b303 b351 b508 b10 b507 (neg2 b85)
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  have b58 : v 58 := u6x0 (d9796 v h) (neg2 b75) b124 b33 b123 b122
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b1 : v 1 := u8x0 (d14220 v h) (neg2 b58) b328 b280 b279 b327 (neg2 b62) (neg2 b84)
  have b35 : v 35 := u14x0 (d14453 v h) (neg2 b378) (neg2 b36) b7 b508 (neg2 b21) b123 b192 b59 (neg2 b444) b33 (neg2 b20) b172 (neg2 b69)
  have b14 : ¬ v 14 := u4x3 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3)
  have b6 : ¬ v 6 := u4x0 h.g2.c238 (neg2 b8) (neg2 b35) (neg2 b36)
  have b183 : ¬ v 183 := u2x0 h.g11.c942 b14
  have b184 : v 184 := u6x2 (d9836 v h) b79 (neg2 b72) b183 b182 b6
  have b16 : v 16 := u2x1 h.g11.c945 (neg2 b184)
  have b24 : ¬ v 24 := u4x3 h.g2.c190 (neg2 b8) (neg2 b16) (neg2 b20)
  have b15 : ¬ v 15 := u4x1 h.g0.c7 (neg2 b1) (neg2 b3) (neg2 b16)
  have b369 : ¬ v 369 := u3x0 h.g22.c2011 (neg2 b93) b24
  have b66 : ¬ v 66 := u3x1 h.g26.c2307 (neg2 b444) b24
  have b367 : ¬ v 367 := u3x0 h.g22.c1995 (neg2 b58) b15
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b365 : ¬ v 365 := u6x2 (d10115 v h) b15 (neg2 b84) b367 b366 b369
  have b614 : v 614 := u9x0 (d12207 v h) b373 (neg2 b378) b7 b37 b33 b612 b508 (neg2 b102)
  exact u2x2 h.g39.c3452 (neg2 b614) b365

theorem d15004 (v : Nat → Prop) (h : Inputs v) : v 9 ∨ v 253 ∨ ¬ v 61 ∨ v 508 ∨ ¬ v 379 ∨ v 29 ∨ v 4 ∨ v 10 ∨ v 373 ∨ ¬ v 62 ∨ v 33 ∨ v 138 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : ¬ v 9 := fun z => rejected (Or.inl z)
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b208 : v 208 := u3x0 (d14252 v h) b29 (neg2 b69)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b263 : ¬ v 263 := u2x0 h.g14.c1245 (neg2 b94)
  have b324 : ¬ v 324 := u2x0 h.g19.c1665 (neg2 b62)
  have b276 : ¬ v 276 := u2x0 h.g14.c1293 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b544 : v 544 := u10x0 (d14993 v h) b508 (neg2 b379) b9 b4 b10 b373 b507 (neg2 b137) (neg2 b69)
  have b6 : v 6 := u3x2 h.g31.c2722 (neg2 b544) (neg2 b61)
  have b81 : v 81 := u10x0 (d13779 v h) b29 (neg2 b27) b263 b88 b10 (neg2 b74) (neg2 b72) b253 (neg2 b6)
  have b325 : ¬ v 325 := u3x0 h.g19.c1682 (neg2 b81) b33
  have b277 : ¬ v 277 := u3x0 h.g15.c1310 (neg2 b81) b33
  have b323 : ¬ v 323 := u7x0 (d12103 v h) (neg2 b137) b327 (neg2 b69) b328 b324 b325
  have b275 : ¬ v 275 := u8x0 (d12104 v h) (neg2 b2) (neg2 b137) b279 (neg2 b69) b280 b276 b277
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  exact u5x5 (d10306 v h) b9 (neg2 b379) b374 b375 b373

theorem d15005 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 21 ∨ v 25 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b8 : v 8 := u8x0 (d14983 v h) (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b29 : ¬ v 29 := u9x0 (d15000 v h) b4 (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b63 : ¬ v 63 := u3x1 h.g27.c2430 (neg2 b476) b29
  have b208 : v 208 := u3x0 (d14252 v h) b29 (neg2 b69)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b444 : v 444 := u5x3 (d7213 v h) (neg2 b476) b443 (neg2 b208) (neg2 b173)
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b351 : ¬ v 351 := u3x0 h.g21.c1875 (neg2 b94) b29
  have b303 : ¬ v 303 := u3x0 h.g17.c1503 (neg2 b94) b29
  have b101 : ¬ v 101 := u4x1 (d14810 v h) b29 (neg2 b94) b242
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b229 : ¬ v 229 := u2x0 h.g12.c1109 b101
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b36 : ¬ v 36 := u18x0 (d15003 v h) b149 b214 (neg2 b102) b303 b351 b508 (neg2 b379) (neg2 b208) b4 (neg2 b8) (neg2 b21) b59 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b612 : ¬ v 612 := u3x0 h.g39.c3440 (neg2 b62) b36
  have b228 : v 228 := u6x5 (d9868 v h) b80 (neg2 b75) b36 b229 b227
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b39 : v 39 := u2x1 h.g12.c1108 (neg2 b228)
  have b9 : v 9 := u13x0 (d15004 v h) b253 (neg2 b61) b508 (neg2 b379) b29 b4 b10 b373 (neg2 b62) b33 b138 (neg2 b69)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b213 : v 213 := u6x3 (d9856 v h) b80 (neg2 b57) b7 b212 b214
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  have b37 : ¬ v 37 := u4x2 h.g1.c108 (neg2 b9) (neg2 b13) (neg2 b39)
  have b34 : ¬ v 34 := u4x2 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b39)
  exact u10x10 (d14012 v h) (neg2 b102) (neg2 b379) b508 b612 b34 b37 b10 b411 b507 b60

theorem d15006 (v : Nat → Prop) (h : Inputs v) : ¬ v 243 ∨ v 9 ∨ ¬ v 36 ∨ ¬ v 29 ∨ ¬ v 21 ∨ v 25 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b243 : v 243 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b4 : v 4 := u8x0 (d15005 v h) (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b8 : v 8 := u8x0 (d14983 v h) (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b7 : ¬ v 7 := u4x1 h.g0.c9 (neg2 b2) (neg2 b4) (neg2 b8)
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b63 : v 63 := u7x0 (d13534 v h) b33 b9 b540 b373 b1 (neg2 b84)
  have b34 : ¬ v 34 := u4x2 h.g2.c233 (neg2 b4) (neg2 b8) (neg2 b36)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b208 : v 208 := u4x1 (d10312 v h) (neg2 b243) b207 b206
  have b92 : ¬ v 92 := u3x1 h.g13.c1183 (neg2 b243) b10
  have b91 : ¬ v 91 := u3x1 (d14542 v h) (neg2 b243) (neg2 b173)
  have b158 : ¬ v 158 := u2x0 h.g9.c831 (neg2 b95)
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b444 : v 444 := u5x3 (d7213 v h) (neg2 b476) b443 (neg2 b208) (neg2 b173)
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b6 : ¬ v 6 := u4x0 h.g2.c238 (neg2 b8) (neg2 b35) (neg2 b36)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b378 : v 378 := u15x0 (d14433 v h) b34 (neg2 b35) (neg2 b36) (neg2 b29) (neg2 b21) b91 b18 (neg2 b27) (neg2 b61) b33 (neg2 b20) b25 b158 b148
  have b379 : ¬ v 379 := u10x0 (d14595 v h) (neg2 b378) (neg2 b63) b9 b37 (neg2 b21) b7 b59 b33 (neg2 b20)
  have b78 : ¬ v 78 := u2x1 h.g29.c2529 b379
  have b58 : ¬ v 58 := u2x1 h.g29.c2528 b379
  have b99 : v 99 := u14x0 (d14611 v h) b78 (neg2 b75) (neg2 b74) (neg2 b73) (neg2 b35) (neg2 b29) (neg2 b36) (neg2 b27) (neg2 b21) b18 (neg2 b20) b92 b148
  have b98 : v 98 := u8x0 (d14973 v h) b58 (neg2 b29) b118 (neg2 b21) b25 (neg2 b62) (neg2 b69)
  have b184 : ¬ v 184 := u2x0 h.g11.c944 (neg2 b99)
  have b13 : v 13 := u7x0 (d14986 v h) (neg2 b98) b79 (neg2 b36) (neg2 b35) (neg2 b476) (neg2 b84)
  have b183 : v 183 := u6x3 (d9836 v h) b79 (neg2 b72) b184 b182 b6
  have b14 : ¬ v 14 := u4x3 h.g0.c12 (neg2 b2) (neg2 b13) (neg2 b4)
  exact u2x2 h.g11.c942 (neg2 b183) b14

theorem d15007 (v : Nat → Prop) (h : Inputs v) : v 9 ∨ ¬ v 36 ∨ ¬ v 29 ∨ ¬ v 21 ∨ v 25 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : ¬ v 9 := fun z => rejected (Or.inl z)
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b8 : v 8 := u8x0 (d14983 v h) (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b4 : v 4 := u8x0 (d15005 v h) (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b7 : ¬ v 7 := u4x1 h.g0.c9 (neg2 b2) (neg2 b4) (neg2 b8)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b70 : ¬ v 70 := u2x0 (d9094 v h) b17
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b243 : ¬ v 243 := u11x0 (d15006 v h) b9 (neg2 b36) (neg2 b29) (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b98 : ¬ v 98 := u5x0 (d10004 v h) b9 b243 b242 b241
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b81 : ¬ v 81 := u10x2 (d10540 v h) b7 b280 (neg2 b62) b1 b70 b328 b279 b33 b327
  have b58 : ¬ v 58 := u8x1 (d14220 v h) b1 b328 b280 b279 b327 (neg2 b62) (neg2 b84)
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b118 : v 118 := u8x3 (d14973 v h) b98 b58 (neg2 b29) (neg2 b21) b25 (neg2 b62) (neg2 b69)
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b94 : ¬ v 94 := u2x1 h.g8.c679 (neg2 b118)
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  have b214 : v 214 := u6x5 (d9856 v h) b80 (neg2 b57) b7 b213 b212
  have b123 : v 123 := u6x4 (d9796 v h) b58 (neg2 b75) b124 b33 b122
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b95 : ¬ v 95 := u2x1 h.g8.c693 (neg2 b123)
  have b16 : ¬ v 16 := u4x3 h.g0.c13 (neg2 b2) (neg2 b15) (neg2 b4)
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  exact u6x6 (d9884 v h) b81 (neg2 b72) b254 b10 b252 b253

theorem d15008 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 79 ∨ v 6 ∨ ¬ v 35 ∨ v 123 ∨ v 118 ∨ ¬ v 36 ∨ ¬ v 29 ∨ v 7 ∨ ¬ v 4 ∨ v 10 ∨ ¬ v 21 ∨ v 25 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 138 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : ¬ v 58 := fun z => rejected (Or.inl z)
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b70 : ¬ v 70 := u2x0 (d9094 v h) b17
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b98 : v 98 := u8x0 (d14973 v h) b58 (neg2 b29) b118 (neg2 b21) b25 (neg2 b62) (neg2 b69)
  have b13 : v 13 := u7x0 (d14986 v h) (neg2 b98) b79 (neg2 b36) (neg2 b35) (neg2 b476) (neg2 b84)
  have b328 : ¬ v 328 := u3x0 h.g19.c1699 (neg2 b98) b1
  have b280 : ¬ v 280 := u3x0 h.g15.c1327 (neg2 b98) b1
  have b14 : ¬ v 14 := u4x3 h.g0.c12 (neg2 b2) (neg2 b13) (neg2 b4)
  have b81 : ¬ v 81 := u10x2 (d10540 v h) b7 b280 (neg2 b62) b1 b70 b328 b279 b33 b327
  have b183 : ¬ v 183 := u2x0 h.g11.c942 b14
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b184 : v 184 := u6x2 (d9836 v h) b79 (neg2 b72) b183 b182 b6
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b100 : v 100 := u2x1 h.g11.c943 (neg2 b184)
  have b102 : v 102 := u2x1 h.g14.c1219 (neg2 b254)
  have b114 : ¬ v 114 := u2x0 h.g7.c668 (neg2 b100)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  exact u4x4 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36) (neg2 b38)

theorem d15009 (v : Nat → Prop) (h : Inputs v) : ¬ v 243 ∨ ¬ v 36 ∨ ¬ v 29 ∨ ¬ v 21 ∨ v 25 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b243 : v 243 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b8 : v 8 := u8x0 (d14983 v h) (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b9 : v 9 := u10x0 (d15007 v h) (neg2 b36) (neg2 b29) (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b5 : ¬ v 5 := u5x3 (d6091 v h) (neg2 b9) (neg2 b8) (neg2 b2) (neg2 b3)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b4 : v 4 := u8x0 (d15005 v h) (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b34 : ¬ v 34 := u4x2 h.g2.c233 (neg2 b4) (neg2 b8) (neg2 b36)
  have b7 : ¬ v 7 := u4x1 h.g0.c9 (neg2 b2) (neg2 b4) (neg2 b8)
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b324 : ¬ v 324 := u2x0 h.g19.c1665 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b208 : v 208 := u4x1 (d10312 v h) (neg2 b243) b207 b206
  have b158 : ¬ v 158 := u2x0 h.g9.c831 (neg2 b95)
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b444 : v 444 := u5x3 (d7213 v h) (neg2 b476) b443 (neg2 b208) (neg2 b173)
  have b6 : ¬ v 6 := u4x0 h.g2.c238 (neg2 b8) (neg2 b35) (neg2 b36)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b378 : v 378 := u15x0 (d14433 v h) b34 (neg2 b35) (neg2 b36) (neg2 b29) (neg2 b21) b91 b18 (neg2 b27) (neg2 b61) b33 (neg2 b20) b25 b158 b148
  have b58 : v 58 := u18x0 (d15008 v h) b79 b6 (neg2 b35) b123 b118 (neg2 b36) (neg2 b29) b7 (neg2 b4) b10 (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b138 (neg2 b69)
  have b328 : v 328 := u17x0 (d14260 v h) b1 (neg2 b58) b59 (neg2 b61) (neg2 b29) (neg2 b27) (neg2 b36) b327 (neg2 b21) (neg2 b378) (neg2 b35) (neg2 b137) (neg2 b20) b324 b5 (neg2 b69)
  have b101 : ¬ v 101 := u8x0 (d14259 v h) b1 (neg2 b58) b25 b327 b279 (neg2 b62) (neg2 b84)
  have b100 : ¬ v 100 := u3x1 h.g19.c1701 (neg2 b328) b17
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b213 : v 213 := u6x3 (d9856 v h) b80 (neg2 b57) b7 b212 b214
  have b183 : v 183 := u6x3 (d9836 v h) b79 (neg2 b72) b184 b182 b6
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  exact u4x4 h.g0.c12 (neg2 b2) (neg2 b13) (neg2 b4) (neg2 b14)

theorem d15010 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 29 ∨ ¬ v 21 ∨ v 25 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b8 : v 8 := u8x0 (d14983 v h) (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b4 : v 4 := u8x0 (d15005 v h) (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b7 : ¬ v 7 := u4x1 h.g0.c9 (neg2 b2) (neg2 b4) (neg2 b8)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b70 : ¬ v 70 := u2x0 (d9094 v h) b17
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b9 : v 9 := u10x0 (d15007 v h) (neg2 b36) (neg2 b29) (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b5 : ¬ v 5 := u5x3 (d6091 v h) (neg2 b9) (neg2 b8) (neg2 b2) (neg2 b3)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b243 : ¬ v 243 := u10x0 (d15009 v h) (neg2 b36) (neg2 b29) (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b81 : ¬ v 81 := u10x2 (d10540 v h) b7 b280 (neg2 b62) b1 b70 b328 b279 b33 b327
  have b58 : ¬ v 58 := u8x1 (d14220 v h) b1 b328 b280 b279 b327 (neg2 b62) (neg2 b84)
  have b98 : v 98 := u8x0 (d14973 v h) b58 (neg2 b29) b118 (neg2 b21) b25 (neg2 b62) (neg2 b69)
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b214 : ¬ v 214 := u2x0 h.g12.c1068 (neg2 b98)
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b213 : v 213 := u6x3 (d9856 v h) b80 (neg2 b57) b7 b212 b214
  have b22 : ¬ v 22 := u4x1 h.g4.c356 (neg2 b20) (neg2 b36) (neg2 b38)
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  have b112 : ¬ v 112 := u2x0 h.g7.c663 b22
  have b14 : ¬ v 14 := u4x3 h.g0.c12 (neg2 b2) (neg2 b13) (neg2 b4)
  have b114 : v 114 := u6x2 (d9788 v h) b58 (neg2 b73) b113 b17 b112
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b24 : v 24 := u2x1 h.g7.c669 (neg2 b114)
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b16 : ¬ v 16 := u4x1 h.g2.c190 (neg2 b8) (neg2 b20) (neg2 b24)
  exact u2x2 h.g14.c1221 (neg2 b254) b16

theorem d15011 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 21 ∨ v 25 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b8 : v 8 := u8x0 (d14983 v h) (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b4 : v 4 := u8x0 (d15005 v h) (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b7 : ¬ v 7 := u4x1 h.g0.c9 (neg2 b2) (neg2 b4) (neg2 b8)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b70 : ¬ v 70 := u2x0 (d9094 v h) b17
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b36 : ¬ v 36 := u9x0 (d15010 v h) (neg2 b29) (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b508 : ¬ v 508 := u3x0 h.g29.c2556 (neg2 b62) b36
  have b612 : ¬ v 612 := u3x0 h.g39.c3440 (neg2 b62) b36
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b444 : v 444 := u5x3 (d7213 v h) (neg2 b476) b443 (neg2 b208) (neg2 b173)
  have b91 : ¬ v 91 := u3x1 h.g12.c1044 (neg2 b208) b7
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b118 : ¬ v 118 := u2x0 h.g8.c679 (neg2 b94)
  have b64 : ¬ v 64 := u5x0 (d14913 v h) (neg2 b29) (neg2 b444) (neg2 b21) (neg2 b476)
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b380 : v 380 := u2x0 h.g30.c2653 b64
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b228 : v 228 := u6x5 (d9868 v h) b80 (neg2 b75) b36 b229 b227
  have b81 : ¬ v 81 := u10x2 (d10540 v h) b7 b280 (neg2 b62) b1 b70 b328 b279 b33 b327
  have b58 : ¬ v 58 := u8x1 (d14220 v h) b1 b328 b280 b279 b327 (neg2 b62) (neg2 b84)
  have b378 : v 378 := u14x0 (d14938 v h) b149 b328 b280 b253 b248 b10 (neg2 b380) (neg2 b4) (neg2 b21) b59 (neg2 b62) b18 (neg2 b69)
  have b39 : v 39 := u2x1 h.g12.c1108 (neg2 b228)
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b98 : v 98 := u8x0 (d14973 v h) b58 (neg2 b29) b118 (neg2 b21) b25 (neg2 b62) (neg2 b69)
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b214 : ¬ v 214 := u2x0 h.g12.c1068 (neg2 b98)
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b24 : ¬ v 24 := u4x3 h.g2.c190 (neg2 b8) (neg2 b16) (neg2 b20)
  have b213 : v 213 := u6x3 (d9856 v h) b80 (neg2 b57) b7 b212 b214
  have b37 : ¬ v 37 := u9x4 (d12458 v h) b24 (neg2 b38) b81 b58 b17 b257 (neg2 b93) (neg2 b73)
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  have b34 : v 34 := u11x8 (d12208 v h) b373 (neg2 b378) b7 (neg2 b137) b37 b33 b612 b508 (neg2 b102) (neg2 b69)
  exact u4x4 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b34) (neg2 b39)

theorem d15012 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ v 25 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b70 : ¬ v 70 := u2x0 (d9094 v h) b17
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b8 : v 8 := u8x0 (d14983 v h) (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  have b4 : v 4 := u8x0 (d15005 v h) (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b7 : ¬ v 7 := u4x1 h.g0.c9 (neg2 b2) (neg2 b4) (neg2 b8)
  have b29 : ¬ v 29 := u8x0 (d15011 v h) (neg2 b21) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b63 : ¬ v 63 := u3x1 h.g27.c2430 (neg2 b476) b29
  have b208 : v 208 := u3x0 (d14252 v h) b29 (neg2 b69)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b444 : v 444 := u5x3 (d7213 v h) (neg2 b476) b443 (neg2 b208) (neg2 b173)
  have b91 : ¬ v 91 := u3x1 h.g12.c1044 (neg2 b208) b7
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b153 : ¬ v 153 := u2x0 h.g9.c817 (neg2 b94)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b351 : ¬ v 351 := u3x0 h.g21.c1875 (neg2 b94) b29
  have b303 : ¬ v 303 := u3x0 h.g17.c1503 (neg2 b94) b29
  have b101 : ¬ v 101 := u4x1 (d14810 v h) b29 (neg2 b94) b242
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b154 : ¬ v 154 := u2x0 h.g9.c819 b99
  have b213 : v 213 := u6x3 (d9856 v h) b80 (neg2 b57) b7 b212 b214
  have b81 : ¬ v 81 := u10x2 (d10540 v h) b7 b280 (neg2 b62) b1 b70 b328 b279 b33 b327
  have b58 : ¬ v 58 := u8x1 (d14220 v h) b1 b328 b280 b279 b327 (neg2 b62) (neg2 b84)
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b14 : ¬ v 14 := u4x3 h.g0.c12 (neg2 b2) (neg2 b13) (neg2 b4)
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b24 : ¬ v 24 := u4x3 h.g2.c190 (neg2 b8) (neg2 b16) (neg2 b20)
  have b37 : ¬ v 37 := u9x4 (d12458 v h) b24 (neg2 b38) b81 b58 b17 b257 (neg2 b93) (neg2 b73)
  have b66 : ¬ v 66 := u3x1 h.g26.c2307 (neg2 b444) b24
  have b78 : ¬ v 78 := u10x0 (d15002 v h) b37 (neg2 b102) (neg2 b61) b303 b351 b508 b10 b507 (neg2 b85)
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b35 : ¬ v 35 := u14x0 (d14629 v h) (neg2 b16) (neg2 b74) b78 b58 (neg2 b75) b91 (neg2 b4) b154 b124 (neg2 b27) b33 b25 b153
  have b34 : v 34 := u10x4 (d14012 v h) (neg2 b102) (neg2 b379) b508 b612 b37 b10 b411 b507 b60
  have b193 : v 193 := u5x1 (d8224 v h) b35 b172 b192 (neg2 b444)
  have b39 : ¬ v 39 := u4x3 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b34)
  exact u2x2 h.g11.c970 (neg2 b193) b39

theorem d15013 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 58 ∨ ¬ v 24 ∨ ¬ v 508 ∨ v 576 ∨ v 444 ∨ v 8 ∨ v 10 ∨ ¬ v 36 ∨ v 124 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inl z))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b98 : ¬ v 98 := u5x0 (d10323 v h) b7 b208 b207 b206
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  have b64 : ¬ v 64 := u3x1 h.g29.c2557 (neg2 b508) b38
  have b123 : v 123 := u6x4 (d9796 v h) b58 (neg2 b75) b124 b33 b122
  have b380 : v 380 := u2x0 h.g30.c2653 b64
  have b91 : v 91 := u2x1 h.g8.c692 (neg2 b123)
  have b95 : ¬ v 95 := u2x1 h.g8.c693 (neg2 b123)
  have b213 : ¬ v 213 := u2x0 h.g12.c1065 (neg2 b91)
  have b5 : v 5 := u3x2 h.g10.c906 (neg2 b173) (neg2 b91)
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b214 : v 214 := u6x5 (d9856 v h) b80 (neg2 b57) b7 b213 b212
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b19 : ¬ v 19 := u4x2 h.g0.c46 (neg2 b5) (neg2 b15) (neg2 b24)
  have b12 : ¬ v 12 := u4x0 h.g2.c195 (neg2 b16) (neg2 b22) (neg2 b24)
  have b411 : v 411 := u10x3 (d13085 v h) b19 b443 b575 b8 (neg2 b62) (neg2 b93) b576 b444 b18
  exact u3x3 h.g24.c2170 (neg2 b411) (neg2 b380) b12

theorem d15014 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 382 ∨ ¬ v 24 ∨ v 576 ∨ v 444 ∨ v 8 ∨ v 149 ∨ ¬ v 36 ∨ v 4 ∨ ¬ v 102 ∨ v 373 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b330 : ¬ v 330 := u2x0 h.g19.c1710 (neg2 b62)
  have b282 : ¬ v 282 := u2x0 h.g15.c1338 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b15 : ¬ v 15 := u4x1 h.g0.c50 (neg2 b7) (neg2 b20) (neg2 b24)
  have b158 : v 158 := u16x1 (d14243 v h) b34 b4 (neg2 b36) (neg2 b102) b149 (neg2 b85) b333 b285 b18 (neg2 b20) b330 b282 (neg2 b75) (neg2 b73) b148
  have b92 : v 92 := u2x1 h.g9.c830 (neg2 b158)
  have b218 : ¬ v 218 := u2x0 h.g12.c1079 (neg2 b92)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b219 : v 219 := u6x3 (d9860 v h) b80 (neg2 b72) b218 b8 b217
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b19 : ¬ v 19 := u4x2 h.g2.c186 (neg2 b6) (neg2 b16) (neg2 b24)
  have b411 : v 411 := u10x3 (d13085 v h) b19 b443 b575 b8 (neg2 b62) (neg2 b93) b576 b444 b18
  have b375 : ¬ v 375 := u4x2 h.g40.c3561 (neg2 b69) (neg2 b137) (neg2 b411)
  have b374 : ¬ v 374 := u4x2 h.g40.c3560 (neg2 b69) (neg2 b137) (neg2 b411)
  exact u5x5 (d10308 v h) b15 (neg2 b382) b374 b375 b373

theorem d15015 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 10 ∨ ¬ v 36 ∨ v 4 ∨ v 25 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b21 : ¬ v 21 := u7x0 (d15012 v h) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b63 : v 63 := u9x0 (d14484 v h) b10 b4 (neg2 b62) b544 b507 b8 (neg2 b85) b60
  have b349 : ¬ v 349 := u2x0 h.g21.c1857 (neg2 b63)
  have b301 : ¬ v 301 := u2x0 h.g17.c1485 (neg2 b63)
  have b444 : ¬ v 444 := u3x0 h.g26.c2304 (neg2 b63) b21
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b352 : ¬ v 352 := u3x0 (d13653 v h) b208 (neg2 b69)
  have b304 : ¬ v 304 := u7x0 (d12715 v h) b207 (neg2 b36) b208 (neg2 b102) b242 (neg2 b69)
  have b508 : v 508 := u11x2 (d14848 v h) b10 b304 b352 b351 b303 b301 b349 (neg2 b62) b507 (neg2 b85)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b259 : v 259 := u6x2 (d9888 v h) b81 (neg2 b73) b21 b257 b258
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b40 : ¬ v 40 := u4x3 h.g4.c358 (neg2 b20) (neg2 b24) (neg2 b36)
  have b66 : ¬ v 66 := u3x1 h.g29.c2559 (neg2 b508) b40
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b7 : ¬ v 7 := u15x0 (d15014 v h) (neg2 b382) (neg2 b24) b576 b444 b8 b149 (neg2 b36) b4 (neg2 b102) b373 (neg2 b20) (neg2 b476) b18 (neg2 b69)
  have b58 : v 58 := u15x1 (d15013 v h) b7 (neg2 b24) (neg2 b508) b576 b444 b8 b10 (neg2 b36) b124 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b6 : v 6 := u8x0 (d14960 v h) (neg2 b377) b4 b444 b544 (neg2 b85) b18 b60
  have b19 : v 19 := u7x4 (d13987 v h) b576 b444 (neg2 b378) b7 b18 (neg2 b69)
  have b35 : ¬ v 35 := u4x2 h.g4.c350 (neg2 b19) (neg2 b20) (neg2 b36)
  have b16 : ¬ v 16 := u4x1 h.g2.c186 (neg2 b6) (neg2 b19) (neg2 b24)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  exact u6x6 (d9884 v h) b81 (neg2 b72) b254 b10 b252 b253

theorem d15016 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ v 508 ∨ ¬ v 27 ∨ ¬ v 61 ∨ v 58 ∨ ¬ v 8 ∨ v 10 ∨ ¬ v 29 ∨ v 21 ∨ ¬ v 20 ∨ ¬ v 62 ∨ v 507 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : ¬ v 22 := fun z => rejected (Or.inl z)
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b112 : ¬ v 112 := u2x0 h.g7.c663 b22
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b114 : v 114 := u6x2 (d9788 v h) b58 (neg2 b73) b113 b17 b112
  have b78 : v 78 := u6x0 (d9812 v h) (neg2 b73) b149 b147 b148 b18
  have b24 : v 24 := u2x1 h.g7.c669 (neg2 b114)
  have b37 : v 37 := u10x1 (d15002 v h) (neg2 b78) (neg2 b102) (neg2 b61) b303 b351 b508 b10 b507 (neg2 b85)
  have b16 : ¬ v 16 := u4x1 h.g2.c190 (neg2 b8) (neg2 b20) (neg2 b24)
  have b35 : ¬ v 35 := u4x2 h.g5.c435 (neg2 b27) (neg2 b29) (neg2 b37)
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b253 : v 253 := u6x5 (d9885 v h) (neg2 b78) (neg2 b72) b254 b10 b252
  exact u2x2 h.g14.c1216 (neg2 b253) b95

theorem d15017 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ v 58 ∨ ¬ v 8 ∨ v 10 ∨ ¬ v 36 ∨ ¬ v 29 ∨ v 25 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b21 : ¬ v 21 := u7x0 (d15012 v h) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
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
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b22 : v 22 := u14x0 (d15016 v h) b508 (neg2 b27) (neg2 b61) b58 (neg2 b8) b10 (neg2 b29) b21 (neg2 b20) (neg2 b62) b507 b18 (neg2 b69)
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  have b123 : v 123 := u6x4 (d9796 v h) b58 (neg2 b75) b124 b33 b122
  have b91 : v 91 := u2x1 h.g8.c692 (neg2 b123)
  have b39 : v 39 := u2x1 h.g8.c694 (neg2 b123)
  have b5 : v 5 := u3x2 h.g10.c906 (neg2 b173) (neg2 b91)
  have b23 : ¬ v 23 := u4x1 h.g4.c357 (neg2 b20) (neg2 b36) (neg2 b39)
  have b14 : ¬ v 14 := u4x1 h.g3.c245 (neg2 b8) (neg2 b36) (neg2 b39)
  have b9 : ¬ v 9 := u5x0 (d6091 v h) (neg2 b8) (neg2 b2) (neg2 b5) (neg2 b3)
  have b65 : ¬ v 65 := u3x1 h.g26.c2306 (neg2 b444) b23
  have b183 : ¬ v 183 := u2x0 h.g11.c942 b14
  have b576 : ¬ v 576 := u2x0 h.g35.c3056 b65
  have b6 : v 6 := u6x5 (d9836 v h) b79 (neg2 b72) b184 b183 b182
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b7 : ¬ v 7 := u11x4 (d13854 v h) (neg2 b36) b59 b576 (neg2 b444) b21 b33 b18 (neg2 b20) (neg2 b5) (neg2 b69)
  have b540 : v 540 := u8x4 (d12961 v h) b33 b9 (neg2 b379) b508 b373 b1 (neg2 b84)
  exact u3x3 h.g31.c2682 (neg2 b540) (neg2 b62) b7

theorem d15018 (v : Nat → Prop) (h : Inputs v) : v 81 ∨ v 253 ∨ ¬ v 8 ∨ v 10 ∨ v 21 ∨ ¬ v 20 ∨ ¬ v 62 ∨ v 257 ∨ v 252 ∨ v 258 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : ¬ v 81 := fun z => rejected (Or.inl z)
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b257 : ¬ v 257 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b258 : ¬ v 258 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b259 : v 259 := u6x2 (d9888 v h) b81 (neg2 b73) b21 b257 b258
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  exact u4x4 h.g2.c190 (neg2 b8) (neg2 b16) (neg2 b20) (neg2 b24)

theorem d15019 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 208 ∨ v 444 ∨ v 58 ∨ ¬ v 8 ∨ v 10 ∨ ¬ v 36 ∨ v 4 ∨ v 21 ∨ v 373 ∨ ¬ v 20 ∨ ¬ v 62 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b276 : ¬ v 276 := u2x0 h.g14.c1293 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b98 : ¬ v 98 := u5x0 (d10323 v h) b7 b208 b207 b206
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b12 : ¬ v 12 := u4x1 h.g2.c188 (neg2 b8) (neg2 b20) (neg2 b22)
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  have b123 : v 123 := u6x4 (d9796 v h) b58 (neg2 b75) b124 b33 b122
  have b91 : v 91 := u2x1 h.g8.c692 (neg2 b123)
  have b95 : ¬ v 95 := u2x1 h.g8.c693 (neg2 b123)
  have b5 : v 5 := u3x2 h.g10.c906 (neg2 b173) (neg2 b91)
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b9 : ¬ v 9 := u5x0 (d6091 v h) (neg2 b8) (neg2 b2) (neg2 b5) (neg2 b3)
  have b81 : v 81 := u10x0 (d15018 v h) b253 (neg2 b8) b10 b21 (neg2 b20) (neg2 b62) b257 b252 b258
  have b539 : ¬ v 539 := u2x0 h.g30.c2667 (neg2 b81)
  have b378 : v 378 := u2x0 h.g27.c2406 (neg2 b81)
  have b411 : ¬ v 411 := u2x0 h.g24.c2163 (neg2 b81)
  have b508 : ¬ v 508 := u2x0 h.g29.c2552 (neg2 b81)
  have b379 : v 379 := u2x0 h.g29.c2532 (neg2 b81)
  have b509 : v 509 := u16x7 (d13161 v h) b508 (neg2 b378) b9 b540 b373 b280 b33 b279 b17 b7 b444 (neg2 b137) b18 b276 (neg2 b69)
  have b544 : v 544 := u10x0 (d14993 v h) b508 (neg2 b379) b9 b4 b10 b373 b507 (neg2 b137) (neg2 b69)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  exact u9x9 (d12043 v h) (neg2 b299) b9 (neg2 b64) b12 b10 b540 b539 (neg2 b84) b411

theorem d15020 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 10 ∨ ¬ v 36 ∨ v 4 ∨ ¬ v 29 ∨ v 25 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : ¬ v 58 := fun z => rejected (Or.inl z)
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b8 : v 8 := u10x0 (d15015 v h) b10 (neg2 b36) b4 b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b21 : ¬ v 21 := u7x0 (d15012 v h) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b330 : ¬ v 330 := u2x0 h.g19.c1710 (neg2 b62)
  have b282 : ¬ v 282 := u2x0 h.g15.c1338 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b444 : ¬ v 444 := u12x0 (d15017 v h) b58 (neg2 b8) b10 (neg2 b36) (neg2 b29) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b7 : v 7 := u15x0 (d15019 v h) b208 b444 b58 (neg2 b8) b10 (neg2 b36) b4 b21 b373 (neg2 b20) (neg2 b62) b33 b18 (neg2 b69)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b158 : v 158 := u16x1 (d14243 v h) b34 b4 (neg2 b36) (neg2 b102) b149 (neg2 b85) b333 b285 b18 (neg2 b20) b330 b282 (neg2 b75) (neg2 b73) b148
  have b92 : v 92 := u2x1 h.g9.c830 (neg2 b158)
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b81 : v 81 := u10x0 (d15018 v h) b253 (neg2 b8) b10 b21 (neg2 b20) (neg2 b62) b257 b252 b258
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b19 : ¬ v 19 := u4x2 h.g2.c182 (neg2 b6) (neg2 b8) (neg2 b20)
  have b5 : ¬ v 5 := u4x0 h.g0.c14 (neg2 b7) (neg2 b6) (neg2 b8)
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  exact u10x10 (d14132 v h) (neg2 b81) b35 b339 b291 b443 (neg2 b102) b444 (neg2 b62) b5 (neg2 b84)

theorem d15021 (v : Nat → Prop) (h : Inputs v) : v 9 ∨ ¬ v 208 ∨ ¬ v 444 ∨ v 10 ∨ ¬ v 36 ∨ v 4 ∨ ¬ v 29 ∨ v 25 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : ¬ v 9 := fun z => rejected (Or.inl z)
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : v 8 := u10x0 (d15015 v h) b10 (neg2 b36) b4 b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b21 : ¬ v 21 := u7x0 (d15012 v h) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b58 : v 58 := u11x0 (d15020 v h) b10 (neg2 b36) b4 (neg2 b29) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b1 : v 1 := u8x0 (d14220 v h) (neg2 b58) b328 b280 b279 b327 (neg2 b62) (neg2 b84)
  have b7 : ¬ v 7 := u4x1 h.g0.c3 (neg2 b1) (neg2 b3) (neg2 b8)
  have b91 : ¬ v 91 := u3x1 h.g12.c1044 (neg2 b208) b7
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b77 : v 77 := u2x0 h.g18.c1655 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b76 : v 76 := u2x0 h.g14.c1283 (neg2 b62)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b272 : ¬ v 272 := u2x0 h.g14.c1269 b88
  have b267 : ¬ v 267 := u2x0 h.g14.c1255 b88
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b544 : v 544 := u10x0 (d14993 v h) b508 (neg2 b379) b9 b4 b10 b373 b507 (neg2 b137) (neg2 b69)
  have b37 : v 37 := u19x1 (d15001 v h) b9 (neg2 b36) b149 (neg2 b102) b303 b351 (neg2 b444) b508 (neg2 b379) (neg2 b208) b4 b10 b373 (neg2 b20) (neg2 b62) b33 b18 (neg2 b69)
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b6 : v 6 := u3x2 h.g31.c2722 (neg2 b544) (neg2 b61)
  have b35 : ¬ v 35 := u4x2 h.g5.c435 (neg2 b27) (neg2 b29) (neg2 b37)
  have b30 : v 30 := u3x2 h.g28.c2431 (neg2 b476) (neg2 b64)
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b38 : ¬ v 38 := u4x3 h.g5.c443 (neg2 b29) (neg2 b30) (neg2 b37)
  have b81 : v 81 := u15x4 (d14240 v h) b95 (neg2 b377) (neg2 b29) b10 (neg2 b27) (neg2 b61) (neg2 b77) (neg2 b72) (neg2 b76) b272 b267 b252 b5 (neg2 b6)
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  exact u6x6 (d9797 v h) (neg2 b81) (neg2 b75) b124 b33 b123 b122

theorem d15022 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ ¬ v 444 ∨ v 10 ∨ ¬ v 36 ∨ v 4 ∨ ¬ v 29 ∨ v 25 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : v 8 := u10x0 (d15015 v h) b10 (neg2 b36) b4 b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b21 : ¬ v 21 := u7x0 (d15012 v h) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b58 : v 58 := u11x0 (d15020 v h) b10 (neg2 b36) b4 (neg2 b29) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b1 : v 1 := u8x0 (d14220 v h) (neg2 b58) b328 b280 b279 b327 (neg2 b62) (neg2 b84)
  have b7 : ¬ v 7 := u4x1 h.g0.c3 (neg2 b1) (neg2 b3) (neg2 b8)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b324 : ¬ v 324 := u2x0 h.g19.c1665 (neg2 b62)
  have b276 : ¬ v 276 := u2x0 h.g14.c1293 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b91 : ¬ v 91 := u3x1 h.g12.c1044 (neg2 b208) b7
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b9 : v 9 := u13x0 (d15021 v h) (neg2 b208) (neg2 b444) b10 (neg2 b36) b4 (neg2 b29) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b5 : ¬ v 5 := u5x3 (d6091 v h) (neg2 b9) (neg2 b8) (neg2 b2) (neg2 b3)
  have b178 : v 178 := u6x5 (d9833 v h) (neg2 b58) (neg2 b57) b179 b177 b5
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b14 : ¬ v 14 := u4x3 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3)
  have b183 : ¬ v 183 := u2x0 h.g11.c942 b14
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b6 : v 6 := u6x5 (d9836 v h) b79 (neg2 b72) b184 b183 b182
  have b81 : v 81 := u10x0 (d15018 v h) b253 (neg2 b8) b10 b21 (neg2 b20) (neg2 b62) b257 b252 b258
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b325 : ¬ v 325 := u3x0 h.g19.c1682 (neg2 b81) b33
  have b277 : ¬ v 277 := u3x0 h.g15.c1310 (neg2 b81) b33
  have b122 : v 122 := u6x5 (d9797 v h) (neg2 b81) (neg2 b75) b124 b33 b123
  have b193 : v 193 := u5x1 (d8224 v h) b35 b172 b192 (neg2 b444)
  have b323 : ¬ v 323 := u7x0 (d12103 v h) (neg2 b137) b327 (neg2 b69) b328 b324 b325
  have b275 : ¬ v 275 := u8x0 (d12104 v h) (neg2 b2) (neg2 b137) b279 (neg2 b69) b280 b276 b277
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b402 : ¬ v 402 := u2x0 h.g24.c2123 b323
  have b401 : ¬ v 401 := u2x0 h.g24.c2120 b275
  have b11 : ¬ v 11 := u4x0 h.g1.c110 (neg2 b13) (neg2 b38) (neg2 b39)
  exact u5x5 (d9722 v h) b59 (neg2 b380) b11 b401 b402

theorem d15023 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ v 10 ∨ ¬ v 36 ∨ v 4 ∨ ¬ v 29 ∨ v 25 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b21 : ¬ v 21 := u7x0 (d15012 v h) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b58 : v 58 := u11x0 (d15020 v h) b10 (neg2 b36) b4 (neg2 b29) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b1 : v 1 := u8x0 (d14220 v h) (neg2 b58) b328 b280 b279 b327 (neg2 b62) (neg2 b84)
  have b8 : v 8 := u10x0 (d15015 v h) b10 (neg2 b36) b4 b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b330 : ¬ v 330 := u2x0 h.g19.c1710 (neg2 b62)
  have b282 : ¬ v 282 := u2x0 h.g15.c1338 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b208 : ¬ v 208 := u12x0 (d15022 v h) (neg2 b444) b10 (neg2 b36) b4 (neg2 b29) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b352 : ¬ v 352 := u3x0 (d13653 v h) b208 (neg2 b69)
  have b304 : ¬ v 304 := u7x0 (d12715 v h) b207 (neg2 b36) b208 (neg2 b102) b242 (neg2 b69)
  have b9 : v 9 := u10x1 (d14923 v h) (neg2 b58) b352 b304 b303 b351 b508 (neg2 b62) b507 (neg2 b84)
  have b5 : ¬ v 5 := u5x3 (d6091 v h) (neg2 b9) (neg2 b8) (neg2 b2) (neg2 b3)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b178 : v 178 := u6x5 (d9833 v h) (neg2 b58) (neg2 b57) b179 b177 b5
  have b78 : ¬ v 78 := u9x1 (d14246 v h) (neg2 b101) b26 b4 (neg2 b85) b333 b285 b330 b282
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  have b14 : ¬ v 14 := u4x3 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3)
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b81 : v 81 := u10x0 (d15018 v h) b253 (neg2 b8) b10 b21 (neg2 b20) (neg2 b62) b257 b252 b258
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  exact u6x6 (d9797 v h) (neg2 b81) (neg2 b75) b124 b33 b123 b122

theorem d15024 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ v 444 ∨ v 7 ∨ ¬ v 378 ∨ ¬ v 377 ∨ ¬ v 8 ∨ v 10 ∨ v 4 ∨ v 21 ∨ ¬ v 20 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b6 : v 6 := u8x0 (d14960 v h) (neg2 b377) b4 b444 b544 (neg2 b85) b18 b60
  have b19 : v 19 := u7x4 (d13987 v h) b576 b444 (neg2 b378) b7 b18 (neg2 b69)
  exact u4x4 h.g2.c182 (neg2 b6) (neg2 b8) (neg2 b19) (neg2 b20)

theorem d15025 (v : Nat → Prop) (h : Inputs v) : v 10 ∨ ¬ v 36 ∨ v 4 ∨ ¬ v 29 ∨ v 25 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : ¬ v 10 := fun z => rejected (Or.inl z)
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b21 : ¬ v 21 := u7x0 (d15012 v h) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b330 : ¬ v 330 := u2x0 h.g19.c1710 (neg2 b62)
  have b282 : ¬ v 282 := u2x0 h.g15.c1338 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b8 : v 8 := u10x0 (d15015 v h) b10 (neg2 b36) b4 b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b58 : v 58 := u11x0 (d15020 v h) b10 (neg2 b36) b4 (neg2 b29) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b1 : v 1 := u8x0 (d14220 v h) (neg2 b58) b328 b280 b279 b327 (neg2 b62) (neg2 b84)
  have b7 : ¬ v 7 := u4x1 h.g0.c3 (neg2 b1) (neg2 b3) (neg2 b8)
  have b444 : ¬ v 444 := u11x0 (d15023 v h) b10 (neg2 b36) b4 (neg2 b29) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b352 : ¬ v 352 := u3x0 (d13653 v h) b208 (neg2 b69)
  have b304 : ¬ v 304 := u7x0 (d12715 v h) b207 (neg2 b36) b208 (neg2 b102) b242 (neg2 b69)
  have b63 : ¬ v 63 := u12x0 (d15024 v h) b444 b7 (neg2 b378) (neg2 b377) (neg2 b8) b10 b4 b21 (neg2 b20) b18 (neg2 b69)
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b9 : v 9 := u10x1 (d14923 v h) (neg2 b58) b352 b304 b303 b351 b508 (neg2 b62) b507 (neg2 b84)
  have b5 : ¬ v 5 := u5x3 (d6091 v h) (neg2 b9) (neg2 b8) (neg2 b2) (neg2 b3)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b178 : v 178 := u6x5 (d9833 v h) (neg2 b58) (neg2 b57) b179 b177 b5
  have b78 : ¬ v 78 := u9x1 (d14246 v h) (neg2 b101) b26 b4 (neg2 b85) b333 b285 b330 b282
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  have b14 : ¬ v 14 := u4x3 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3)
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b81 : v 81 := u10x0 (d15018 v h) b253 (neg2 b8) b10 b21 (neg2 b20) (neg2 b62) b257 b252 b258
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  exact u6x6 (d9797 v h) (neg2 b81) (neg2 b75) b124 b33 b123 b122

theorem d15026 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ ¬ v 10 ∨ ¬ v 36 ∨ ¬ v 29 ∨ v 25 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b21 : ¬ v 21 := u7x0 (d15012 v h) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b6 : ¬ v 6 := u4x0 h.g2.c211 (neg2 b10) (neg2 b27) (neg2 b29)
  have b183 : v 183 := u6x3 (d9836 v h) b79 (neg2 b72) b184 b182 b6
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b31 : ¬ v 31 := u4x3 h.g2.c220 (neg2 b10) (neg2 b14) (neg2 b29)
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  have b576 : ¬ v 576 := u2x0 h.g35.c3056 b65
  have b13 : v 13 := u9x0 (d14471 v h) b576 (neg2 b381) b508 b21 b575 b59 b33 (neg2 b93)
  have b9 : ¬ v 9 := u4x0 h.g0.c24 (neg2 b13) (neg2 b10) (neg2 b14)
  have b1 : ¬ v 1 := u4x0 h.g0.c6 (neg2 b13) (neg2 b3) (neg2 b14)
  have b540 : v 540 := u7x3 (d13534 v h) b63 b33 b9 b373 b1 (neg2 b84)
  have b5 : v 5 := u9x0 (d14524 v h) b1 (neg2 b10) (neg2 b14) b179 b63 (neg2 b444) b33 (neg2 b84)
  have b7 : v 7 := u3x2 h.g31.c2682 (neg2 b540) (neg2 b62)
  exact u11x11 (d13854 v h) (neg2 b36) b59 b576 (neg2 b444) (neg2 b7) b21 b33 b18 (neg2 b20) (neg2 b5) (neg2 b69)

theorem d15027 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 15 ∨ ¬ v 5 ∨ v 38 ∨ ¬ v 22 ∨ v 8 ∨ v 444 ∨ v 21 ∨ v 373 ∨ ¬ v 62 ∨ v 257 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b257 : ¬ v 257 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b64 : ¬ v 64 := u3x1 h.g29.c2557 (neg2 b508) b38
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b259 : v 259 := u6x2 (d9888 v h) b81 (neg2 b73) b21 b257 b258
  have b380 : v 380 := u2x0 h.g30.c2653 b64
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b19 : ¬ v 19 := u4x2 h.g0.c46 (neg2 b5) (neg2 b15) (neg2 b24)
  have b11 : ¬ v 11 := u4x0 h.g0.c55 (neg2 b15) (neg2 b22) (neg2 b24)
  have b411 : v 411 := u10x3 (d13085 v h) b19 b443 b575 b8 (neg2 b62) (neg2 b93) b576 b444 b18
  have b375 : ¬ v 375 := u4x2 h.g40.c3561 (neg2 b69) (neg2 b137) (neg2 b411)
  have b374 : ¬ v 374 := u4x2 h.g40.c3560 (neg2 b69) (neg2 b137) (neg2 b411)
  exact u5x5 (d10303 v h) b11 (neg2 b380) b374 b375 b373

theorem d15028 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ v 9 ∨ v 508 ∨ v 304 ∨ v 352 ∨ v 351 ∨ v 303 ∨ ¬ v 62 ∨ v 507 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b304 : ¬ v 304 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b352 : ¬ v 352 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b303 : ¬ v 303 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b348 : ¬ v 348 := u2x0 h.g21.c1845 (neg2 b62)
  have b300 : ¬ v 300 := u2x0 h.g17.c1473 (neg2 b62)
  have b349 : ¬ v 349 := u2x0 h.g21.c1857 (neg2 b63)
  have b301 : ¬ v 301 := u2x0 h.g17.c1485 (neg2 b63)
  have b347 : ¬ v 347 := u7x3 (d10092 v h) b9 (neg2 b84) b352 b349 b351 b348
  have b299 : ¬ v 299 := u7x2 (d10036 v h) b9 (neg2 b84) b301 b300 b303 b304
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  exact u2x2 h.g29.c2560 (neg2 b509) b299

theorem d15029 (v : Nat → Prop) (h : Inputs v) : v 9 ∨ v 508 ∨ ¬ v 5 ∨ v 540 ∨ v 544 ∨ v 304 ∨ v 352 ∨ v 444 ∨ v 4 ∨ v 351 ∨ v 303 ∨ v 373 ∨ ¬ v 62 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : ¬ v 9 := fun z => rejected (Or.inl z)
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b304 : ¬ v 304 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b352 : ¬ v 352 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b303 : ¬ v 303 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b63 : ¬ v 63 := u10x0 (d15028 v h) b9 b508 b304 b352 b351 b303 (neg2 b62) b507 (neg2 b84)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b1 : v 1 := u7x5 (d13534 v h) b63 b33 b9 b540 b373 (neg2 b84)
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b411 : v 411 := u8x1 (d14573 v h) b4 b18 b544 b444 (neg2 b85) b6 b60
  have b375 : ¬ v 375 := u4x2 h.g40.c3561 (neg2 b69) (neg2 b137) (neg2 b411)
  have b374 : ¬ v 374 := u4x2 h.g40.c3560 (neg2 b69) (neg2 b137) (neg2 b411)
  exact u5x5 (d10306 v h) b9 (neg2 b379) b374 b375 b373

theorem d15030 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 58 ∨ v 8 ∨ ¬ v 36 ∨ v 4 ∨ ¬ v 29 ∨ v 25 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b21 : ¬ v 21 := u7x0 (d15012 v h) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b10 : v 10 := u10x0 (d15025 v h) (neg2 b36) b4 (neg2 b29) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b444 : ¬ v 444 := u10x0 (d15026 v h) (neg2 b10) (neg2 b36) (neg2 b29) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b304 : ¬ v 304 := u7x0 (d12715 v h) b207 (neg2 b36) b208 (neg2 b102) b242 (neg2 b69)
  have b352 : ¬ v 352 := u3x0 (d13653 v h) b208 (neg2 b69)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b98 : ¬ v 98 := u5x0 (d10323 v h) b7 b208 b207 b206
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  have b123 : v 123 := u6x4 (d9796 v h) b58 (neg2 b75) b124 b33 b122
  have b91 : v 91 := u2x1 h.g8.c692 (neg2 b123)
  have b213 : ¬ v 213 := u2x0 h.g12.c1065 (neg2 b91)
  have b5 : v 5 := u3x2 h.g10.c906 (neg2 b173) (neg2 b91)
  have b214 : v 214 := u6x5 (d9856 v h) b80 (neg2 b57) b7 b213 b212
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b508 : ¬ v 508 := u13x0 (d15027 v h) (neg2 b15) (neg2 b5) b38 (neg2 b22) b8 b444 b21 b373 (neg2 b62) b257 b18 (neg2 b69)
  have b9 : v 9 := u16x0 (d15029 v h) b508 (neg2 b5) b540 b544 b304 b352 b444 b4 b351 b303 b373 (neg2 b62) b33 b18 (neg2 b69)
  have b6 : ¬ v 6 := u4x2 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b10)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b377 : ¬ v 377 := u8x1 (d14960 v h) b6 b4 b444 b544 (neg2 b85) b18 b60
  have b61 : ¬ v 61 := u3x1 h.g27.c2429 (neg2 b476) b27
  exact u2x2 h.g26.c2275 b377 b61

theorem d15031 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 382 ∨ ¬ v 7 ∨ v 8 ∨ v 444 ∨ ¬ v 36 ∨ v 4 ∨ v 21 ∨ v 373 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 257 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b257 : ¬ v 257 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b259 : v 259 := u6x2 (d9888 v h) b81 (neg2 b73) b21 b257 b258
  have b24 : ¬ v 24 := u15x2 (d15014 v h) (neg2 b7) (neg2 b382) b576 b444 b8 b149 (neg2 b36) b4 (neg2 b102) b373 (neg2 b20) (neg2 b476) b18 (neg2 b69)
  exact u2x2 h.g14.c1235 (neg2 b259) b24

theorem d15032 (v : Nat → Prop) (h : Inputs v) : v 9 ∨ v 508 ∨ v 13 ∨ ¬ v 7 ∨ v 58 ∨ v 544 ∨ v 304 ∨ v 352 ∨ v 444 ∨ ¬ v 36 ∨ v 4 ∨ v 21 ∨ v 373 ∨ ¬ v 20 ∨ ¬ v 62 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : ¬ v 9 := fun z => rejected (Or.inl z)
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inl z))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b304 : ¬ v 304 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b352 : ¬ v 352 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b98 : ¬ v 98 := u5x0 (d10004 v h) b9 b243 b242 b241
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  have b123 : v 123 := u6x4 (d9796 v h) b58 (neg2 b75) b124 b33 b122
  have b91 : v 91 := u2x1 h.g8.c692 (neg2 b123)
  have b5 : v 5 := u3x2 h.g10.c906 (neg2 b173) (neg2 b91)
  have b19 : ¬ v 19 := u4x2 h.g0.c42 (neg2 b5) (neg2 b7) (neg2 b20)
  have b540 : v 540 := u16x3 (d15029 v h) b9 b508 (neg2 b5) b544 b304 b352 b444 b4 b351 b303 b373 (neg2 b62) b33 b18 (neg2 b69)
  have b576 : v 576 := u9x3 (d13753 v h) b575 b21 b508 b19 b443 b444 b507 (neg2 b93)
  have b65 : ¬ v 65 := u3x1 h.g31.c2684 (neg2 b540) b13
  exact u2x2 h.g35.c3056 (neg2 b576) b65

theorem d15033 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 8 ∨ ¬ v 36 ∨ v 4 ∨ ¬ v 29 ∨ v 25 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : ¬ v 58 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b10 : v 10 := u10x0 (d15025 v h) (neg2 b36) b4 (neg2 b29) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b444 : ¬ v 444 := u10x0 (d15026 v h) (neg2 b10) (neg2 b36) (neg2 b29) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b21 : ¬ v 21 := u7x0 (d15012 v h) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b304 : ¬ v 304 := u7x0 (d12715 v h) b207 (neg2 b36) b208 (neg2 b102) b242 (neg2 b69)
  have b352 : ¬ v 352 := u3x0 (d13653 v h) b208 (neg2 b69)
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b330 : ¬ v 330 := u2x0 h.g19.c1710 (neg2 b62)
  have b282 : ¬ v 282 := u2x0 h.g15.c1338 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b7 : v 7 := u12x0 (d15030 v h) b58 b8 (neg2 b36) b4 (neg2 b29) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b158 : v 158 := u16x1 (d14243 v h) b34 b4 (neg2 b36) (neg2 b102) b149 (neg2 b85) b333 b285 b18 (neg2 b20) b330 b282 (neg2 b75) (neg2 b73) b148
  have b92 : v 92 := u2x1 h.g9.c830 (neg2 b158)
  have b39 : v 39 := u2x1 h.g9.c832 (neg2 b158)
  have b218 : ¬ v 218 := u2x0 h.g12.c1079 (neg2 b92)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b13 : ¬ v 13 := u4x1 h.g1.c105 (neg2 b7) (neg2 b36) (neg2 b39)
  have b219 : v 219 := u6x3 (d9860 v h) b80 (neg2 b72) b218 b8 b217
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b32 : ¬ v 32 := u4x3 h.g2.c221 (neg2 b10) (neg2 b16) (neg2 b29)
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b508 : ¬ v 508 := u14x0 (d15031 v h) (neg2 b382) (neg2 b7) b8 b444 (neg2 b36) b4 b21 b373 (neg2 b20) (neg2 b476) b257 b18 (neg2 b69)
  have b9 : v 9 := u18x0 (d15032 v h) b508 b13 (neg2 b7) b58 b544 b304 b352 b444 (neg2 b36) b4 b21 b373 (neg2 b20) (neg2 b62) b33 b18 (neg2 b69)
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b79 : v 79 := u6x0 (d9832 v h) (neg2 b57) b179 b177 b5 b178
  have b381 : v 381 := u2x0 h.g33.c2953 (neg2 b79)
  have b576 : ¬ v 576 := u2x0 h.g35.c3057 (neg2 b79)
  exact u9x9 (d14471 v h) b13 b576 (neg2 b381) b508 b21 b575 b59 b33 (neg2 b93)

theorem d15034 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 36 ∨ v 4 ∨ ¬ v 29 ∨ v 25 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b21 : ¬ v 21 := u7x0 (d15012 v h) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b10 : v 10 := u10x0 (d15025 v h) (neg2 b36) b4 (neg2 b29) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b444 : ¬ v 444 := u10x0 (d15026 v h) (neg2 b10) (neg2 b36) (neg2 b29) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b304 : ¬ v 304 := u7x0 (d12715 v h) b207 (neg2 b36) b208 (neg2 b102) b242 (neg2 b69)
  have b352 : ¬ v 352 := u3x0 (d13653 v h) b208 (neg2 b69)
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b58 : v 58 := u11x0 (d15033 v h) b8 (neg2 b36) b4 (neg2 b29) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b1 : v 1 := u8x0 (d14220 v h) (neg2 b58) b328 b280 b279 b327 (neg2 b62) (neg2 b84)
  have b6 : v 6 := u8x0 (d14960 v h) (neg2 b377) b4 b444 b544 (neg2 b85) b18 b60
  have b9 : ¬ v 9 := u4x1 h.g0.c4 (neg2 b1) (neg2 b3) (neg2 b10)
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b508 : v 508 := u10x6 (d14923 v h) (neg2 b58) b9 b352 b304 b303 b351 (neg2 b62) b507 (neg2 b84)
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b259 : v 259 := u6x2 (d9888 v h) b81 (neg2 b73) b21 b257 b258
  have b219 : v 219 := u6x3 (d9860 v h) b80 (neg2 b72) b218 b8 b217
  have b19 : v 19 := u10x0 (d13085 v h) b443 b575 b411 b8 (neg2 b62) (neg2 b93) b576 b444 b18
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  exact u4x4 h.g2.c186 (neg2 b6) (neg2 b16) (neg2 b19) (neg2 b24)

theorem d15035 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 8 ∨ v 444 ∨ ¬ v 36 ∨ v 4 ∨ v 21 ∨ v 607 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 257 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b607 : ¬ v 607 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b257 : ¬ v 257 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b259 : v 259 := u6x2 (d9888 v h) b81 (neg2 b73) b21 b257 b258
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b40 : ¬ v 40 := u4x3 h.g4.c358 (neg2 b20) (neg2 b24) (neg2 b36)
  have b16 : ¬ v 16 := u4x1 h.g2.c190 (neg2 b8) (neg2 b20) (neg2 b24)
  have b66 : ¬ v 66 := u3x1 h.g29.c2559 (neg2 b508) b40
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b411 : ¬ v 411 := u3x0 h.g24.c2172 (neg2 b382) b16
  have b19 : v 19 := u6x0 (d14728 v h) b411 b444 b576 b18 (neg2 b69)
  have b6 : ¬ v 6 := u4x0 h.g2.c182 (neg2 b8) (neg2 b19) (neg2 b20)
  have b35 : ¬ v 35 := u4x2 h.g4.c350 (neg2 b19) (neg2 b20) (neg2 b36)
  have b27 : ¬ v 27 := u11x2 (d14723 v h) b411 b4 b16 (neg2 b24) b444 b576 (neg2 b476) b18 b6 (neg2 b69)
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b377 : ¬ v 377 := u12x2 (d14729 v h) b66 (neg2 b19) b27 b16 (neg2 b24) b444 b18 (neg2 b101) b607 b6 b60
  exact u2x2 h.g26.c2275 b377 b61

theorem d15036 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 58 ∨ v 508 ∨ ¬ v 8 ∨ v 208 ∨ v 444 ∨ ¬ v 36 ∨ v 4 ∨ v 21 ∨ v 59 ∨ ¬ v 20 ∨ ¬ v 62 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b304 : ¬ v 304 := u7x0 (d12715 v h) b207 (neg2 b36) b208 (neg2 b102) b242 (neg2 b69)
  have b352 : ¬ v 352 := u3x0 (d13653 v h) b208 (neg2 b69)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b98 : ¬ v 98 := u5x0 (d10323 v h) b7 b208 b207 b206
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  have b157 : ¬ v 157 := u2x0 h.g9.c829 b38
  have b123 : v 123 := u6x4 (d9796 v h) b58 (neg2 b75) b124 b33 b122
  have b91 : v 91 := u2x1 h.g8.c692 (neg2 b123)
  have b39 : v 39 := u2x1 h.g8.c694 (neg2 b123)
  have b5 : v 5 := u3x2 h.g10.c906 (neg2 b173) (neg2 b91)
  have b14 : ¬ v 14 := u4x1 h.g3.c245 (neg2 b8) (neg2 b36) (neg2 b39)
  have b9 : ¬ v 9 := u5x0 (d6091 v h) (neg2 b8) (neg2 b2) (neg2 b5) (neg2 b3)
  have b63 : ¬ v 63 := u10x0 (d15028 v h) b9 b508 b304 b352 b351 b303 (neg2 b62) b507 (neg2 b84)
  have b544 : v 544 := u16x4 (d15029 v h) b9 b508 (neg2 b5) b540 b304 b352 b444 b4 b351 b303 b373 (neg2 b62) b33 b18 (neg2 b69)
  have b1 : v 1 := u7x5 (d13534 v h) b63 b33 b9 b540 b373 (neg2 b84)
  have b78 : ¬ v 78 := u2x1 h.g31.c2719 (neg2 b544)
  have b65 : ¬ v 65 := u3x1 h.g31.c2725 (neg2 b544) b14
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  have b576 : ¬ v 576 := u2x0 h.g35.c3056 b65
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b13 : v 13 := u9x0 (d14471 v h) b576 (neg2 b381) b508 b21 b575 b59 b33 (neg2 b93)
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b34 : ¬ v 34 := u4x2 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b39)
  exact u6x6 (d9820 v h) b78 (neg2 b75) b158 b159 b157 b34

theorem d15037 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 508 ∨ ¬ v 8 ∨ v 208 ∨ v 444 ∨ ¬ v 10 ∨ ¬ v 36 ∨ v 4 ∨ v 21 ∨ v 59 ∨ ¬ v 20 ∨ ¬ v 62 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : ¬ v 58 := fun z => rejected (Or.inl z)
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b7 : v 7 := u15x0 (d15036 v h) b58 b508 (neg2 b8) b208 b444 (neg2 b36) b4 b21 b59 (neg2 b20) (neg2 b62) b33 b18 (neg2 b69)
  have b9 : ¬ v 9 := u4x1 h.g0.c19 (neg2 b7) (neg2 b8) (neg2 b10)
  have b98 : ¬ v 98 := u5x0 (d10004 v h) b9 b243 b242 b241
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  have b123 : v 123 := u6x4 (d9796 v h) b58 (neg2 b75) b124 b33 b122
  have b91 : v 91 := u2x1 h.g8.c692 (neg2 b123)
  have b39 : v 39 := u2x1 h.g8.c694 (neg2 b123)
  have b5 : v 5 := u3x2 h.g10.c906 (neg2 b173) (neg2 b91)
  have b14 : ¬ v 14 := u4x1 h.g3.c245 (neg2 b8) (neg2 b36) (neg2 b39)
  have b6 : ¬ v 6 := u4x2 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b8)
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b19 : ¬ v 19 := u4x2 h.g0.c42 (neg2 b5) (neg2 b7) (neg2 b20)
  have b183 : ¬ v 183 := u2x0 h.g11.c942 b14
  have b79 : v 79 := u6x0 (d9836 v h) (neg2 b72) b184 b183 b182 b6
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  exact u9x9 (d10522 v h) b6 b288 (neg2 b93) b19 (neg2 b79) b336 b340 b292 (neg2 b85)

theorem d15038 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ v 4 ∨ ¬ v 29 ∨ v 25 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b21 : ¬ v 21 := u7x0 (d15012 v h) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b607 : ¬ v 607 := u2x0 (d8418 v h) b25
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b10 : v 10 := u10x0 (d15025 v h) (neg2 b36) b4 (neg2 b29) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b444 : ¬ v 444 := u10x0 (d15026 v h) (neg2 b10) (neg2 b36) (neg2 b29) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b352 : ¬ v 352 := u3x0 (d13653 v h) b208 (neg2 b69)
  have b304 : ¬ v 304 := u7x0 (d12715 v h) b207 (neg2 b36) b208 (neg2 b102) b242 (neg2 b69)
  have b8 : v 8 := u10x0 (d15034 v h) (neg2 b36) b4 (neg2 b29) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b508 : ¬ v 508 := u12x0 (d15035 v h) (neg2 b8) b444 (neg2 b36) b4 b21 b607 (neg2 b20) (neg2 b476) b257 b18 (neg2 b69)
  have b58 : v 58 := u15x0 (d15037 v h) b508 (neg2 b8) b208 b444 (neg2 b10) (neg2 b36) b4 b21 b59 (neg2 b20) (neg2 b62) b33 b18 (neg2 b69)
  have b1 : v 1 := u8x0 (d14220 v h) (neg2 b58) b328 b280 b279 b327 (neg2 b62) (neg2 b84)
  have b9 : v 9 := u10x1 (d14923 v h) (neg2 b58) b352 b304 b303 b351 b508 (neg2 b62) b507 (neg2 b84)
  exact u4x4 h.g0.c4 (neg2 b1) (neg2 b9) (neg2 b3) (neg2 b10)

theorem d15039 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 10 ∨ ¬ v 379 ∨ v 508 ∨ v 4 ∨ ¬ v 62 ∨ v 507 ∨ ¬ v 85 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  exact u10x10 (d14451 v h) b4 b508 (neg2 b379) b10 (neg2 b62) b544 b507 b8 (neg2 b85) b60

theorem d15040 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ v 328 ∨ v 280 ∨ v 373 ∨ ¬ v 62 ∨ v 33 ∨ v 138 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inl z))
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b324 : ¬ v 324 := u2x0 h.g19.c1665 (neg2 b62)
  have b276 : ¬ v 276 := u2x0 h.g14.c1293 (neg2 b62)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b325 : ¬ v 325 := u3x0 h.g19.c1682 (neg2 b81) b33
  have b277 : ¬ v 277 := u3x0 h.g15.c1310 (neg2 b81) b33
  have b323 : ¬ v 323 := u7x0 (d12103 v h) (neg2 b137) b327 (neg2 b69) b328 b324 b325
  have b275 : ¬ v 275 := u8x0 (d12104 v h) (neg2 b2) (neg2 b137) b279 (neg2 b69) b280 b276 b277
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  exact u4x4 (d10300 v h) (neg2 b81) b374 b375 b373

theorem d15041 (v : Nat → Prop) (h : Inputs v) : v 10 ∨ ¬ v 379 ∨ v 253 ∨ v 508 ∨ v 4 ∨ v 81 ∨ v 21 ∨ ¬ v 20 ∨ ¬ v 62 ∨ v 33 ∨ ¬ v 85 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : ¬ v 10 := fun z => rejected (Or.inl z)
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b8 : v 8 := u9x0 (d15039 v h) b10 (neg2 b379) b508 b4 (neg2 b62) b507 (neg2 b85) b60
  exact u10x10 (d15018 v h) b81 b253 (neg2 b8) b10 b21 (neg2 b20) (neg2 b62) b257 b252 b258

theorem d15042 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 29 ∨ v 25 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b21 : ¬ v 21 := u7x0 (d15012 v h) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b81 : ¬ v 81 := u8x0 (d15040 v h) b328 b280 b373 (neg2 b62) b33 b138 (neg2 b69)
  have b259 : v 259 := u6x2 (d9888 v h) b81 (neg2 b73) b21 b257 b258
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b36 : ¬ v 36 := u9x0 (d15038 v h) b4 (neg2 b29) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b27 : v 27 := u4x2 (d8494 v h) (neg2 b62) b36 b172
  have b508 : ¬ v 508 := u3x0 h.g29.c2556 (neg2 b62) b36
  have b612 : ¬ v 612 := u3x0 h.g39.c3440 (neg2 b62) b36
  have b228 : v 228 := u6x5 (d9868 v h) b80 (neg2 b75) b36 b229 b227
  have b444 : v 444 := u5x3 (d7213 v h) (neg2 b476) b443 (neg2 b208) (neg2 b173)
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b39 : v 39 := u2x1 h.g12.c1108 (neg2 b228)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b10 : v 10 := u12x0 (d15041 v h) (neg2 b379) b253 b508 b4 b81 b21 (neg2 b20) (neg2 b62) b33 (neg2 b85) (neg2 b69)
  have b6 : ¬ v 6 := u4x0 h.g2.c211 (neg2 b10) (neg2 b27) (neg2 b29)
  have b183 : v 183 := u6x3 (d9836 v h) b79 (neg2 b72) b184 b182 b6
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b31 : ¬ v 31 := u4x3 h.g2.c220 (neg2 b10) (neg2 b14) (neg2 b29)
  have b37 : ¬ v 37 := u4x2 h.g3.c248 (neg2 b10) (neg2 b14) (neg2 b39)
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  have b576 : ¬ v 576 := u2x0 h.g35.c3056 b65
  have b378 : v 378 := u11x0 (d14922 v h) (neg2 b381) (neg2 b14) b328 b280 (neg2 b10) (neg2 b379) b373 (neg2 b62) b138 (neg2 b69)
  have b13 : v 13 := u9x0 (d14471 v h) b576 (neg2 b381) b508 b21 b575 b59 b33 (neg2 b93)
  have b9 : ¬ v 9 := u4x0 h.g0.c24 (neg2 b13) (neg2 b10) (neg2 b14)
  have b34 : ¬ v 34 := u4x2 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b39)
  have b249 : v 249 := u6x3 (d9880 v h) b81 (neg2 b57) b248 b9 b247
  have b7 : v 7 := u11x2 (d12208 v h) b373 (neg2 b378) (neg2 b137) b37 b33 b612 b508 b34 (neg2 b102) (neg2 b69)
  have b15 : v 15 := u2x1 h.g13.c1207 (neg2 b249)
  exact u4x4 h.g0.c50 (neg2 b7) (neg2 b15) (neg2 b20) (neg2 b24)

theorem d15043 (v : Nat → Prop) (h : Inputs v) : ¬ v 540 ∨ ¬ v 444 ∨ ¬ v 36 ∨ v 21 ∨ v 59 ∨ ¬ v 20 ∨ ¬ v 62 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b540 : v 540 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b7 : v 7 := u3x2 h.g31.c2682 (neg2 b540) (neg2 b62)
  have b5 : v 5 := u3x2 h.g31.c2681 (neg2 b540) (neg2 b61)
  have b576 : v 576 := u11x2 (d13854 v h) (neg2 b36) b59 (neg2 b444) (neg2 b7) b21 b33 b18 (neg2 b20) (neg2 b5) (neg2 b69)
  have b19 : ¬ v 19 := u4x2 h.g0.c42 (neg2 b5) (neg2 b7) (neg2 b20)
  exact u3x3 h.g35.c3060 (neg2 b576) (neg2 b61) b19

theorem d15044 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ ¬ v 36 ∨ v 10 ∨ ¬ v 29 ∨ v 25 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b21 : ¬ v 21 := u7x0 (d15012 v h) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b4 : v 4 := u8x0 (d15042 v h) (neg2 b29) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b58 : ¬ v 58 := u8x1 (d14220 v h) b1 b328 b280 b279 b327 (neg2 b62) (neg2 b84)
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b81 : ¬ v 81 := u8x0 (d15040 v h) b328 b280 b373 (neg2 b62) b33 b138 (neg2 b69)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b77 : v 77 := u2x0 h.g18.c1655 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b76 : v 76 := u2x0 h.g14.c1283 (neg2 b62)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b272 : ¬ v 272 := u2x0 h.g14.c1269 b88
  have b267 : ¬ v 267 := u2x0 h.g14.c1255 b88
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b8 : ¬ v 8 := u12x2 (d15017 v h) (neg2 b444) b58 b10 (neg2 b36) (neg2 b29) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b540 : ¬ v 540 := u10x0 (d15043 v h) (neg2 b444) (neg2 b36) b21 b59 (neg2 b20) (neg2 b62) b33 b18 (neg2 b69)
  have b9 : v 9 := u7x2 (d13534 v h) b63 b33 b540 b373 b1 (neg2 b84)
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b178 : v 178 := u6x5 (d9832 v h) b79 (neg2 b57) b179 b177 b5
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b14 : ¬ v 14 := u4x3 h.g0.c12 (neg2 b2) (neg2 b13) (neg2 b4)
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b183 : ¬ v 183 := u2x0 h.g11.c942 b14
  have b35 : ¬ v 35 := u15x4 (d14461 v h) b14 b279 b91 b327 b81 b10 b1 (neg2 b476) (neg2 b61) b33 b8 b25 (neg2 b85) (neg2 b84)
  have b22 : ¬ v 22 := u4x1 h.g4.c356 (neg2 b20) (neg2 b36) (neg2 b38)
  have b6 : v 6 := u6x5 (d9836 v h) b79 (neg2 b72) b184 b183 b182
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b377 : ¬ v 377 := u15x1 (d14240 v h) b95 (neg2 b29) b10 b81 (neg2 b27) (neg2 b61) (neg2 b77) (neg2 b72) (neg2 b76) b272 b267 b252 b5 (neg2 b6)
  have b78 : v 78 := u6x0 (d9812 v h) (neg2 b73) b149 b147 b148 b18
  exact u2x2 h.g26.c2277 b377 (neg2 b78)

theorem d15045 (v : Nat → Prop) (h : Inputs v) : v 540 ∨ v 15 ∨ ¬ v 7 ∨ v 608 ∨ ¬ v 382 ∨ v 576 ∨ ¬ v 101 ∨ v 444 ∨ v 1 ∨ v 59 ∨ v 25 ∨ ¬ v 20 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b540 : ¬ v 540 := fun z => rejected (Or.inl z)
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b323 : ¬ v 323 := u10x0 (d13262 v h) b540 b1 b17 (neg2 b20) (neg2 b7) (neg2 b93) b576 b444 (neg2 b84)
  have b365 : ¬ v 365 := u7x0 (d12670 v h) b540 (neg2 b382) b15 b59 b1 (neg2 b84)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b610 : ¬ v 610 := u2x0 h.g38.c3411 b365
  have b374 : v 374 := u5x2 (d10308 v h) b15 (neg2 b382) b375 b373
  have b275 : ¬ v 275 := u5x1 (d10488 v h) b25 b610 b608 (neg2 b101)
  exact u2x2 h.g23.c2056 (neg2 b374) b275

theorem d15046 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 8 ∨ ¬ v 36 ∨ v 10 ∨ ¬ v 29 ∨ v 25 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b444 : ¬ v 444 := u10x0 (d15044 v h) (neg2 b36) b10 (neg2 b29) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b21 : ¬ v 21 := u7x0 (d15012 v h) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b81 : ¬ v 81 := u8x0 (d15040 v h) b328 b280 b373 (neg2 b62) b33 b138 (neg2 b69)
  have b259 : v 259 := u6x2 (d9888 v h) b81 (neg2 b73) b21 b257 b258
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b40 : ¬ v 40 := u4x3 h.g4.c358 (neg2 b20) (neg2 b24) (neg2 b36)
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b4 : v 4 := u8x0 (d15042 v h) (neg2 b29) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b58 : ¬ v 58 := u8x1 (d14220 v h) b1 b328 b280 b279 b327 (neg2 b62) (neg2 b84)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b354 : ¬ v 354 := u2x0 h.g21.c1890 (neg2 b62)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b66 : ¬ v 66 := u3x1 h.g29.c2559 (neg2 b508) b40
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b596 : ¬ v 596 := u2x0 h.g37.c3271 b66
  have b608 : ¬ v 608 := u2x0 h.g38.c3394 b66
  have b7 : v 7 := u15x0 (d15013 v h) b58 (neg2 b24) (neg2 b508) b576 b444 b8 b10 (neg2 b36) b124 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b15 : ¬ v 15 := u4x1 h.g0.c50 (neg2 b7) (neg2 b20) (neg2 b24)
  have b540 : v 540 := u13x0 (d15045 v h) b15 (neg2 b7) b608 (neg2 b382) b576 (neg2 b101) b444 b1 b59 b25 (neg2 b20) (neg2 b69)
  have b64 : v 64 := u2x1 h.g31.c2677 (neg2 b540)
  have b9 : v 9 := u3x2 h.g31.c2683 (neg2 b540) (neg2 b63)
  have b355 : ¬ v 355 := u2x0 h.g21.c1902 (neg2 b64)
  have b30 : v 30 := u3x2 h.g28.c2431 (neg2 b476) (neg2 b64)
  have b38 : v 38 := u3x2 h.g29.c2557 (neg2 b508) (neg2 b64)
  have b11 : ¬ v 11 := u4x1 h.g0.c79 (neg2 b9) (neg2 b29) (neg2 b30)
  have b22 : ¬ v 22 := u4x1 h.g4.c356 (neg2 b20) (neg2 b36) (neg2 b38)
  have b112 : ¬ v 112 := u2x0 h.g7.c663 b22
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b114 : v 114 := u6x2 (d9788 v h) b58 (neg2 b73) b113 b17 b112
  have b78 : v 78 := u6x0 (d9812 v h) (neg2 b73) b149 b147 b148 b18
  have b98 : v 98 := u2x1 h.g7.c667 (neg2 b114)
  have b380 : v 380 := u2x0 h.g30.c2655 (neg2 b78)
  have b543 : ¬ v 543 := u2x0 h.g31.c2705 (neg2 b78)
  have b305 : ¬ v 305 := u7x0 (d11128 v h) b596 b373 b11 b15 (neg2 b98) (neg2 b380)
  have b358 : ¬ v 358 := u3x0 h.g21.c1925 (neg2 b98) b11
  have b546 : v 546 := u5x1 (d10135 v h) b305 b544 b543 (neg2 b85)
  have b353 : ¬ v 353 := u6x4 (d10100 v h) b22 (neg2 b93) b354 b355 b358
  exact u2x2 h.g31.c2735 (neg2 b546) b353

theorem d15048 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 208 ∨ ¬ v 36 ∨ v 10 ∨ v 58 ∨ ¬ v 4 ∨ v 81 ∨ v 124 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 138 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b98 : ¬ v 98 := u5x0 (d10323 v h) b7 b208 b207 b206
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  have b123 : v 123 := u6x4 (d9796 v h) b58 (neg2 b75) b124 b33 b122
  have b91 : v 91 := u2x1 h.g8.c692 (neg2 b123)
  have b95 : ¬ v 95 := u2x1 h.g8.c693 (neg2 b123)
  have b213 : ¬ v 213 := u2x0 h.g12.c1065 (neg2 b91)
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b214 : v 214 := u6x5 (d9856 v h) b80 (neg2 b57) b7 b213 b212
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  exact u4x4 h.g0.c13 (neg2 b2) (neg2 b15) (neg2 b4) (neg2 b16)

theorem d15049 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 508 ∨ v 304 ∨ v 352 ∨ v 10 ∨ v 351 ∨ v 303 ∨ ¬ v 62 ∨ v 507 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inl z))
  have b304 : ¬ v 304 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b352 : ¬ v 352 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b303 : ¬ v 303 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b349 : ¬ v 349 := u3x0 h.g21.c1859 (neg2 b78) b10
  have b301 : ¬ v 301 := u3x0 h.g17.c1487 (neg2 b78) b10
  exact u11x11 (d14848 v h) b10 b304 b508 b352 b351 b303 b301 b349 (neg2 b62) b507 (neg2 b85)

theorem d15050 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ ¬ v 7 ∨ ¬ v 36 ∨ v 149 ∨ v 58 ∨ ¬ v 4 ∨ ¬ v 102 ∨ ¬ v 20 ∨ ¬ v 62 ∨ v 33 ∨ ¬ v 2 ∨ v 18 ∨ ¬ v 173 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b158 : v 158 := u12x3 (d14035 v h) (neg2 b36) b159 b149 (neg2 b20) (neg2 b75) (neg2 b73) b78 (neg2 b7) (neg2 b2) b18 b148
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  have b92 : v 92 := u2x1 h.g9.c830 (neg2 b158)
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b5 : ¬ v 5 := u4x1 h.g0.c8 (neg2 b2) (neg2 b4) (neg2 b6)
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b123 : v 123 := u6x4 (d9796 v h) b58 (neg2 b75) b124 b33 b122
  exact u2x2 h.g8.c692 (neg2 b123) b91

theorem d15051 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ v 10 ∨ ¬ v 29 ∨ v 25 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b21 : ¬ v 21 := u7x0 (d15012 v h) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b4 : v 4 := u8x0 (d15042 v h) (neg2 b29) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b58 : ¬ v 58 := u8x1 (d14220 v h) b1 b328 b280 b279 b327 (neg2 b62) (neg2 b84)
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b81 : ¬ v 81 := u8x0 (d15040 v h) b328 b280 b373 (neg2 b62) b33 b138 (neg2 b69)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b444 : ¬ v 444 := u10x0 (d15044 v h) (neg2 b36) b10 (neg2 b29) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b352 : ¬ v 352 := u3x0 (d13653 v h) b208 (neg2 b69)
  have b304 : ¬ v 304 := u7x0 (d12715 v h) b207 (neg2 b36) b208 (neg2 b102) b242 (neg2 b69)
  have b7 : v 7 := u13x0 (d15048 v h) b208 (neg2 b36) b10 b58 (neg2 b4) b81 b124 (neg2 b20) (neg2 b476) b33 b138 (neg2 b69)
  have b78 : v 78 := u13x0 (d15050 v h) (neg2 b7) (neg2 b36) b149 b58 (neg2 b4) (neg2 b102) (neg2 b20) (neg2 b62) b33 (neg2 b2) b18 (neg2 b173)
  have b8 : ¬ v 8 := u4x3 h.g0.c9 (neg2 b2) (neg2 b7) (neg2 b4)
  have b508 : v 508 := u10x1 (d15049 v h) (neg2 b78) b304 b352 b10 b351 b303 (neg2 b62) b507 (neg2 b85)
  exact u11x11 (d15046 v h) (neg2 b508) b8 (neg2 b36) b10 (neg2 b29) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)

theorem d15052 (v : Nat → Prop) (h : Inputs v) : v 10 ∨ ¬ v 29 ∨ v 25 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : ¬ v 10 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b4 : v 4 := u8x0 (d15042 v h) (neg2 b29) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b21 : ¬ v 21 := u7x0 (d15012 v h) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b81 : ¬ v 81 := u8x0 (d15040 v h) b328 b280 b373 (neg2 b62) b33 b138 (neg2 b69)
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b36 : ¬ v 36 := u9x0 (d15051 v h) b10 (neg2 b29) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b27 : v 27 := u4x2 (d8494 v h) (neg2 b62) b36 b172
  have b508 : ¬ v 508 := u3x0 h.g29.c2556 (neg2 b62) b36
  have b612 : ¬ v 612 := u3x0 h.g39.c3440 (neg2 b62) b36
  have b228 : v 228 := u6x5 (d9868 v h) b80 (neg2 b75) b36 b229 b227
  have b444 : v 444 := u5x3 (d7213 v h) (neg2 b476) b443 (neg2 b208) (neg2 b173)
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b39 : v 39 := u2x1 h.g12.c1108 (neg2 b228)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b15 : ¬ v 15 := u4x1 h.g0.c13 (neg2 b2) (neg2 b4) (neg2 b16)
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b9 : v 9 := u6x4 (d9880 v h) b81 (neg2 b57) b248 b249 b247
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b178 : v 178 := u6x5 (d9832 v h) b79 (neg2 b57) b179 b177 b5
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b34 : ¬ v 34 := u4x2 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b39)
  have b37 : ¬ v 37 := u4x2 h.g1.c108 (neg2 b9) (neg2 b13) (neg2 b39)
  exact u10x10 (d14012 v h) (neg2 b102) (neg2 b379) b508 b612 b34 b37 b10 b411 b507 b60

theorem d15053 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 29 ∨ v 25 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b21 : ¬ v 21 := u7x0 (d15012 v h) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b4 : v 4 := u8x0 (d15042 v h) (neg2 b29) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b58 : ¬ v 58 := u8x1 (d14220 v h) b1 b328 b280 b279 b327 (neg2 b62) (neg2 b84)
  have b10 : v 10 := u8x0 (d15052 v h) (neg2 b29) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b9 : ¬ v 9 := u4x1 h.g0.c10 (neg2 b2) (neg2 b4) (neg2 b10)
  have b98 : ¬ v 98 := u5x0 (d10004 v h) b9 b243 b242 b241
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b81 : ¬ v 81 := u8x0 (d15040 v h) b328 b280 b373 (neg2 b62) b33 b138 (neg2 b69)
  have b259 : v 259 := u6x2 (d9888 v h) b81 (neg2 b73) b21 b257 b258
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b40 : ¬ v 40 := u4x3 h.g4.c358 (neg2 b20) (neg2 b24) (neg2 b36)
  have b444 : ¬ v 444 := u10x0 (d15026 v h) (neg2 b10) (neg2 b36) (neg2 b29) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  have b352 : ¬ v 352 := u3x0 (d13653 v h) b208 (neg2 b69)
  have b304 : ¬ v 304 := u7x0 (d12715 v h) b207 (neg2 b36) b208 (neg2 b102) b242 (neg2 b69)
  have b123 : v 123 := u6x4 (d9796 v h) b58 (neg2 b75) b124 b33 b122
  have b91 : v 91 := u2x1 h.g8.c692 (neg2 b123)
  have b248 : ¬ v 248 := u2x0 h.g13.c1203 (neg2 b91)
  have b5 : v 5 := u3x2 h.g10.c906 (neg2 b173) (neg2 b91)
  have b249 : v 249 := u6x3 (d9880 v h) b81 (neg2 b57) b248 b9 b247
  have b15 : v 15 := u2x1 h.g13.c1207 (neg2 b249)
  have b16 : ¬ v 16 := u4x3 h.g0.c13 (neg2 b2) (neg2 b15) (neg2 b4)
  have b7 : ¬ v 7 := u4x0 h.g0.c50 (neg2 b15) (neg2 b20) (neg2 b24)
  have b19 : ¬ v 19 := u4x2 h.g0.c46 (neg2 b5) (neg2 b15) (neg2 b24)
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b63 : v 63 := u7x0 (d13534 v h) b33 b9 b540 b373 b1 (neg2 b84)
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b508 : v 508 := u10x2 (d15028 v h) (neg2 b63) b9 b304 b352 b351 b303 (neg2 b62) b507 (neg2 b84)
  have b411 : v 411 := u6x1 (d14728 v h) b19 b444 b576 b18 (neg2 b69)
  have b66 : ¬ v 66 := u3x1 h.g29.c2559 (neg2 b508) b40
  have b382 : ¬ v 382 := u3x1 h.g24.c2172 (neg2 b411) b16
  exact u2x2 h.g37.c3247 b382 b66

theorem d15054 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 25 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b21 : ¬ v 21 := u7x0 (d15012 v h) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b81 : ¬ v 81 := u8x0 (d15040 v h) b328 b280 b373 (neg2 b62) b33 b138 (neg2 b69)
  have b259 : v 259 := u6x2 (d9888 v h) b81 (neg2 b73) b21 b257 b258
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b4 : v 4 := u8x0 (d15042 v h) (neg2 b29) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b10 : v 10 := u8x0 (d15052 v h) (neg2 b29) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b9 : ¬ v 9 := u4x1 h.g0.c10 (neg2 b2) (neg2 b4) (neg2 b10)
  have b36 : ¬ v 36 := u8x0 (d15053 v h) (neg2 b29) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b444 : v 444 := u5x3 (d7213 v h) (neg2 b476) b443 (neg2 b208) (neg2 b173)
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b249 : v 249 := u6x3 (d9880 v h) b81 (neg2 b57) b248 b9 b247
  have b540 : v 540 := u7x3 (d13534 v h) b63 b33 b9 b373 b1 (neg2 b84)
  have b15 : v 15 := u2x1 h.g13.c1207 (neg2 b249)
  have b7 : v 7 := u3x2 h.g31.c2682 (neg2 b540) (neg2 b62)
  exact u4x4 h.g0.c50 (neg2 b7) (neg2 b15) (neg2 b20) (neg2 b24)

theorem d15055 (v : Nat → Prop) (h : Inputs v) : v 10 ∨ v 576 ∨ v 508 ∨ ¬ v 379 ∨ v 21 ∨ v 507 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : ¬ v 10 := fun z => rejected (Or.inl z)
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b347 : ¬ v 347 := u7x0 (d14522 v h) b18 b10 b576 (neg2 b379) b21 (neg2 b69)
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b429 : ¬ v 429 := u2x0 h.g25.c2236 (neg2 b299)
  have b578 : v 578 := u6x3 (d10206 v h) b21 (neg2 b299) b576 b575 (neg2 b93)
  have b430 : v 430 := u5x3 (d9912 v h) b60 (neg2 b379) b10 b429
  have b329 : ¬ v 329 := u3x1 h.g35.c3075 (neg2 b578) b18
  exact u2x2 h.g25.c2238 (neg2 b430) b329

theorem d15056 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 8 ∨ ¬ v 10 ∨ ¬ v 27 ∨ ¬ v 444 ∨ v 101 ∨ v 63 ∨ v 179 ∨ v 243 ∨ v 373 ∨ ¬ v 476 ∨ v 33 ∨ v 138 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b218 : v 218 := u6x2 (d9860 v h) b80 (neg2 b72) b219 b8 b217
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b1 : ¬ v 1 := u10x2 (d14247 v h) b101 b7 b8 (neg2 b3) b217 (neg2 b72) (neg2 b57) b80 b212
  have b5 : ¬ v 5 := u12x1 (d14978 v h) b7 b101 b63 b243 (neg2 b27) b8 b373 (neg2 b476) b33 b138 (neg2 b69)
  exact u9x9 (d14524 v h) b5 b1 (neg2 b10) (neg2 b14) b179 b63 (neg2 b444) b33 (neg2 b84)

theorem d15057 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 36 ∨ v 25 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b21 : ¬ v 21 := u7x0 (d15012 v h) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b29 : ¬ v 29 := u7x0 (d15054 v h) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b63 : ¬ v 63 := u3x1 h.g27.c2430 (neg2 b476) b29
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b208 : v 208 := u3x0 (d14252 v h) b29 (neg2 b69)
  have b444 : v 444 := u5x3 (d7213 v h) (neg2 b476) b443 (neg2 b208) (neg2 b173)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b81 : ¬ v 81 := u8x0 (d15040 v h) b328 b280 b373 (neg2 b62) b33 b138 (neg2 b69)
  have b259 : v 259 := u6x2 (d9888 v h) b81 (neg2 b73) b21 b257 b258
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b262 : ¬ v 262 := u2x0 h.g14.c1241 b88
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b263 : ¬ v 263 := u2x0 h.g14.c1245 (neg2 b94)
  have b264 : v 264 := u6x2 (d9893 v h) b81 (neg2 b74) b262 b29 b263
  have b32 : v 32 := u2x1 h.g14.c1249 (neg2 b264)
  have b19 : ¬ v 19 := u4x0 h.g3.c326 (neg2 b24) (neg2 b27) (neg2 b32)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b10 : v 10 := u8x0 (d15055 v h) b576 b508 (neg2 b379) b21 b507 b18 (neg2 b69)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b101 : ¬ v 101 := u4x0 (d10462 v h) b29 b243 b242
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b218 : v 218 := u6x2 (d9860 v h) b80 (neg2 b72) b219 b8 b217
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b7 : v 7 := u14x0 (d15056 v h) b8 (neg2 b10) (neg2 b27) (neg2 b444) b101 b63 b179 b243 b373 (neg2 b476) b33 b138 (neg2 b69)
  have b5 : ¬ v 5 := u11x9 (d13854 v h) (neg2 b36) b59 b576 (neg2 b444) (neg2 b7) b21 b33 b18 (neg2 b20) (neg2 b69)
  have b1 : v 1 := u9x1 (d14524 v h) b5 (neg2 b10) (neg2 b14) b179 b63 (neg2 b444) b33 (neg2 b84)
  have b178 : v 178 := u6x5 (d9832 v h) b79 (neg2 b57) b179 b177 b5
  have b13 : ¬ v 13 := u4x1 h.g0.c6 (neg2 b1) (neg2 b3) (neg2 b14)
  exact u2x2 h.g10.c928 (neg2 b178) b13

theorem d15058 (v : Nat → Prop) (h : Inputs v) : v 1 ∨ ¬ v 13 ∨ v 123 ∨ v 4 ∨ ¬ v 8 ∨ v 540 ∨ v 40 ∨ ¬ v 36 ∨ ¬ v 10 ∨ v 576 ∨ ¬ v 444 ∨ v 63 ∨ v 184 ∨ ¬ v 102 ∨ v 373 ∨ ¬ v 20 ∨ ¬ v 62 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : ¬ v 1 := fun z => rejected (Or.inl z)
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b184 : ¬ v 184 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b543 : ¬ v 543 := u3x0 h.g31.c2712 (neg2 b376) b4
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b58 : ¬ v 58 := u8x1 (d14220 v h) b1 b328 b280 b279 b327 (neg2 b62) (neg2 b84)
  have b9 : v 9 := u7x2 (d13534 v h) b63 b33 b540 b373 b1 (neg2 b84)
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b14 : ¬ v 14 := u4x3 h.g0.c24 (neg2 b9) (neg2 b13) (neg2 b10)
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b183 : ¬ v 183 := u2x0 h.g11.c942 b14
  have b22 : ¬ v 22 := u4x1 h.g4.c356 (neg2 b20) (neg2 b36) (neg2 b38)
  have b12 : ¬ v 12 := u4x1 h.g3.c244 (neg2 b8) (neg2 b36) (neg2 b38)
  have b6 : v 6 := u6x5 (d9836 v h) b79 (neg2 b72) b184 b183 b182
  have b64 : ¬ v 64 := u3x1 h.g26.c2305 (neg2 b444) b22
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b380 : v 380 := u2x0 h.g30.c2653 b64
  have b544 : ¬ v 544 := u2x0 h.g31.c2718 b64
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b193 : v 193 := u5x1 (d8224 v h) b35 b172 b192 (neg2 b444)
  have b329 : ¬ v 329 := u10x0 (d12160 v h) b576 b543 b4 (neg2 b85) b18 b575 b544 b22 (neg2 b93)
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b434 : ¬ v 434 := u2x0 h.g25.c2249 b329
  have b34 : ¬ v 34 := u4x2 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b39)
  have b433 : v 433 := u5x4 (d9916 v h) b60 (neg2 b380) b12 b434
  have b281 : ¬ v 281 := u7x0 (d8780 v h) b507 b40 b34 b612 b508 (neg2 b102)
  exact u2x2 h.g25.c2246 (neg2 b433) b281

theorem d15059 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 4 ∨ ¬ v 36 ∨ v 25 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b21 : ¬ v 21 := u7x0 (d15012 v h) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b29 : ¬ v 29 := u7x0 (d15054 v h) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b63 : ¬ v 63 := u3x1 h.g27.c2430 (neg2 b476) b29
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b208 : v 208 := u3x0 (d14252 v h) b29 (neg2 b69)
  have b444 : v 444 := u5x3 (d7213 v h) (neg2 b476) b443 (neg2 b208) (neg2 b173)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b81 : ¬ v 81 := u8x0 (d15040 v h) b328 b280 b373 (neg2 b62) b33 b138 (neg2 b69)
  have b259 : v 259 := u6x2 (d9888 v h) b81 (neg2 b73) b21 b257 b258
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b262 : ¬ v 262 := u2x0 h.g14.c1241 b88
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b263 : ¬ v 263 := u2x0 h.g14.c1245 (neg2 b94)
  have b264 : v 264 := u6x2 (d9893 v h) b81 (neg2 b74) b262 b29 b263
  have b32 : v 32 := u2x1 h.g14.c1249 (neg2 b264)
  have b19 : ¬ v 19 := u4x0 h.g3.c326 (neg2 b24) (neg2 b27) (neg2 b32)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b10 : v 10 := u8x0 (d15055 v h) b576 b508 (neg2 b379) b21 b507 b18 (neg2 b69)
  have b8 : v 8 := u8x0 (d15057 v h) (neg2 b36) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b37 : ¬ v 37 := u4x3 h.g2.c243 (neg2 b8) (neg2 b10) (neg2 b36)
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b540 : ¬ v 540 := u10x0 (d15043 v h) (neg2 b444) (neg2 b36) b21 b59 (neg2 b20) (neg2 b62) b33 b18 (neg2 b69)
  have b40 : ¬ v 40 := u4x3 h.g4.c358 (neg2 b20) (neg2 b24) (neg2 b36)
  have b101 : ¬ v 101 := u4x0 (d10462 v h) b29 b243 b242
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b91 : ¬ v 91 := u3x1 h.g12.c1044 (neg2 b208) b7
  have b213 : v 213 := u6x3 (d9856 v h) b80 (neg2 b57) b7 b212 b214
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  have b1 : v 1 := u20x0 (d15058 v h) (neg2 b13) b123 b4 (neg2 b8) b540 b40 (neg2 b36) (neg2 b10) b576 (neg2 b444) b63 b184 (neg2 b102) b373 (neg2 b20) (neg2 b62) b33 b18 (neg2 b69)
  have b9 : ¬ v 9 := u4x1 h.g0.c4 (neg2 b1) (neg2 b3) (neg2 b10)
  have b98 : ¬ v 98 := u5x0 (d10004 v h) b9 b243 b242 b241
  have b58 : ¬ v 58 := u10x0 (d14923 v h) b9 b352 b304 b303 b351 b508 (neg2 b62) b507 (neg2 b84)
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  exact u4x4 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36) (neg2 b38)

theorem d15060 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 8 ∨ v 540 ∨ ¬ v 10 ∨ v 63 ∨ v 373 ∨ v 33 ∨ ¬ v 3 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u4x0 h.g0.c3 (neg2 b7) (neg2 b3) (neg2 b8)
  have b9 : ¬ v 9 := u4x1 h.g0.c19 (neg2 b7) (neg2 b8) (neg2 b10)
  exact u7x7 (d13534 v h) b63 b33 b9 b540 b373 b1 (neg2 b84)

theorem d15061 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ v 25 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b21 : ¬ v 21 := u7x0 (d15012 v h) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b29 : ¬ v 29 := u7x0 (d15054 v h) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b63 : ¬ v 63 := u3x1 h.g27.c2430 (neg2 b476) b29
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b208 : v 208 := u3x0 (d14252 v h) b29 (neg2 b69)
  have b444 : v 444 := u5x3 (d7213 v h) (neg2 b476) b443 (neg2 b208) (neg2 b173)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b81 : ¬ v 81 := u8x0 (d15040 v h) b328 b280 b373 (neg2 b62) b33 b138 (neg2 b69)
  have b259 : v 259 := u6x2 (d9888 v h) b81 (neg2 b73) b21 b257 b258
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b262 : ¬ v 262 := u2x0 h.g14.c1241 b88
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b263 : ¬ v 263 := u2x0 h.g14.c1245 (neg2 b94)
  have b264 : v 264 := u6x2 (d9893 v h) b81 (neg2 b74) b262 b29 b263
  have b32 : v 32 := u2x1 h.g14.c1249 (neg2 b264)
  have b19 : ¬ v 19 := u4x0 h.g3.c326 (neg2 b24) (neg2 b27) (neg2 b32)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b10 : v 10 := u8x0 (d15055 v h) b576 b508 (neg2 b379) b21 b507 b18 (neg2 b69)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b540 : ¬ v 540 := u10x0 (d15043 v h) (neg2 b444) (neg2 b36) b21 b59 (neg2 b20) (neg2 b62) b33 b18 (neg2 b69)
  have b8 : v 8 := u8x0 (d15057 v h) (neg2 b36) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b7 : ¬ v 7 := u9x0 (d15060 v h) (neg2 b8) b540 (neg2 b10) b63 b373 b33 (neg2 b3) (neg2 b84)
  have b4 : v 4 := u9x1 (d15059 v h) b7 (neg2 b36) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b9 : ¬ v 9 := u4x1 h.g0.c10 (neg2 b2) (neg2 b4) (neg2 b10)
  exact u7x7 (d13534 v h) b63 b33 b9 b540 b373 b1 (neg2 b84)

theorem d15062 (v : Nat → Prop) (h : Inputs v) : ¬ v 65 ∨ ¬ v 32 ∨ ¬ v 444 ∨ ¬ v 24 ∨ ¬ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b31 : v 31 := u3x2 h.g28.c2432 (neg2 b476) (neg2 b65)
  have b23 : v 23 := u3x2 h.g26.c2306 (neg2 b444) (neg2 b65)
  exact u4x4 h.g4.c336 (neg2 b23) (neg2 b24) (neg2 b31) (neg2 b32)

theorem d15064 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ v 34 ∨ ¬ v 13 ∨ ¬ v 381 ∨ ¬ v 39 ∨ v 36 ∨ ¬ v 10 ∨ v 28 ∨ ¬ v 94 ∨ v 508 ∨ v 29 ∨ ¬ v 102 ∨ v 579 ∨ ¬ v 62 ∨ v 507 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b381 : v 381 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b612 : ¬ v 612 := u3x0 h.g39.c3440 (neg2 b62) b36
  have b14 : ¬ v 14 := u4x3 h.g0.c24 (neg2 b9) (neg2 b13) (neg2 b10)
  have b37 : ¬ v 37 := u4x2 h.g1.c108 (neg2 b9) (neg2 b13) (neg2 b39)
  have b411 : ¬ v 411 := u3x0 h.g24.c2171 (neg2 b381) b14
  have b347 : v 347 := u9x2 (d13822 v h) b508 b612 b37 b34 (neg2 b102) b411 b507 b60
  have b281 : ¬ v 281 := u7x0 (d12167 v h) b37 b34 b507 (neg2 b102) b508 b612
  have b614 : ¬ v 614 := u3x0 h.g39.c3457 (neg2 b347) b37
  have b582 : ¬ v 582 := u3x0 h.g35.c3119 (neg2 b347) b29
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b509 : ¬ v 509 := u9x4 (d12622 v h) (neg2 b62) b582 b614 b579 b28 (neg2 b94) b36 (neg2 b102)
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  exact u2x2 h.g24.c2190 (neg2 b414) b329

theorem d15065 (v : Nat → Prop) (h : Inputs v) : v 25 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : ¬ v 25 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b262 : ¬ v 262 := u2x0 h.g14.c1241 b88
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b579 : ¬ v 579 := u2x0 (d8417 v h) b25
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b21 : ¬ v 21 := u7x0 (d15012 v h) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b81 : ¬ v 81 := u8x0 (d15040 v h) b328 b280 b373 (neg2 b62) b33 b138 (neg2 b69)
  have b259 : v 259 := u6x2 (d9888 v h) b81 (neg2 b73) b21 b257 b258
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b29 : ¬ v 29 := u7x0 (d15054 v h) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b63 : ¬ v 63 := u3x1 h.g27.c2430 (neg2 b476) b29
  have b208 : v 208 := u3x0 (d14252 v h) b29 (neg2 b69)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b444 : v 444 := u5x3 (d7213 v h) (neg2 b476) b443 (neg2 b208) (neg2 b173)
  have b263 : ¬ v 263 := u2x0 h.g14.c1245 (neg2 b94)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b264 : v 264 := u6x2 (d9893 v h) b81 (neg2 b74) b262 b29 b263
  have b32 : v 32 := u2x1 h.g14.c1249 (neg2 b264)
  have b28 : ¬ v 28 := u4x2 h.g4.c330 (neg2 b20) (neg2 b24) (neg2 b32)
  have b19 : ¬ v 19 := u4x0 h.g3.c326 (neg2 b24) (neg2 b27) (neg2 b32)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b10 : v 10 := u8x0 (d15055 v h) b576 b508 (neg2 b379) b21 b507 b18 (neg2 b69)
  have b36 : ¬ v 36 := u7x0 (d15061 v h) b25 (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b612 : ¬ v 612 := u3x0 h.g39.c3440 (neg2 b62) b36
  have b228 : v 228 := u6x5 (d9868 v h) b80 (neg2 b75) b36 b229 b227
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b39 : v 39 := u2x1 h.g12.c1108 (neg2 b228)
  have b65 : ¬ v 65 := u5x0 (d15062 v h) (neg2 b32) (neg2 b444) (neg2 b24) (neg2 b476)
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  have b13 : v 13 := u9x0 (d14471 v h) b576 (neg2 b381) b508 b21 b575 b59 b33 (neg2 b93)
  have b34 : ¬ v 34 := u4x2 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b39)
  have b9 : ¬ v 9 := u16x0 (d15064 v h) b34 (neg2 b13) (neg2 b381) (neg2 b39) b36 (neg2 b10) b28 (neg2 b94) b508 b29 (neg2 b102) b579 (neg2 b62) b507 b60
  have b249 : v 249 := u6x3 (d9880 v h) b81 (neg2 b57) b248 b9 b247
  have b15 : v 15 := u2x1 h.g13.c1207 (neg2 b249)
  have b7 : ¬ v 7 := u4x0 h.g0.c50 (neg2 b15) (neg2 b20) (neg2 b24)
  have b40 : ¬ v 40 := u4x3 h.g1.c112 (neg2 b13) (neg2 b15) (neg2 b39)
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b281 : ¬ v 281 := u7x0 (d8780 v h) b507 b40 b34 b612 b508 (neg2 b102)
  have b1 : v 1 := u7x5 (d13534 v h) b63 b33 b9 b540 b373 (neg2 b84)
  have b437 : ¬ v 437 := u2x0 h.g25.c2257 b281
  have b14 : ¬ v 14 := u4x3 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3)
  have b438 : v 438 := u5x2 (d9920 v h) b60 (neg2 b381) b14 b437
  have b359 : ¬ v 359 := u2x1 h.g25.c2261 (neg2 b438)
  have b329 : v 329 := u2x1 h.g25.c2260 (neg2 b438)
  have b582 : ¬ v 582 := u2x0 h.g35.c3114 b359
  have b509 : v 509 := u5x2 (d10126 v h) b34 (neg2 b329) b508 b507
  have b614 : ¬ v 614 := u3x0 h.g39.c3454 (neg2 b329) b34
  exact u9x9 (d12622 v h) (neg2 b62) b582 b614 b579 (neg2 b509) b28 (neg2 b94) b36 (neg2 b102)

theorem d15066 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ v 7 ∨ ¬ v 378 ∨ v 4 ∨ ¬ v 35 ∨ v 81 ∨ ¬ v 63 ∨ v 576 ∨ ¬ v 29 ∨ ¬ v 36 ∨ ¬ v 21 ∨ v 10 ∨ v 544 ∨ v 92 ∨ ¬ v 27 ∨ v 59 ∨ ¬ v 20 ∨ ¬ v 62 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b411 : ¬ v 411 := u5x0 (d14092 v h) b7 (neg2 b378) (neg2 b137) (neg2 b69)
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b579 : ¬ v 579 := u3x0 h.g35.c3093 (neg2 b378) b28
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b584 : ¬ v 584 := u3x0 h.g36.c3144 (neg2 b63) b37
  have b580 : ¬ v 580 := u3x0 h.g35.c3102 (neg2 b62) b28
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b330 : ¬ v 330 := u2x0 h.g19.c1710 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b583 : ¬ v 583 := u2x0 (d8439 v h) b33
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b254 : ¬ v 254 := u16x0 (d14987 v h) b576 b544 (neg2 b94) (neg2 b36) (neg2 b35) b158 b92 (neg2 b29) b4 (neg2 b21) b579 (neg2 b20) (neg2 b62) b18 (neg2 b69)
  have b26 : v 26 := u12x0 (d14900 v h) (neg2 b94) b411 b576 b580 (neg2 b29) b4 b544 (neg2 b21) b579 b18 (neg2 b69)
  have b253 : v 253 := u6x5 (d9884 v h) b81 (neg2 b72) b254 b10 b252
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b34 : ¬ v 34 := u4x2 h.g5.c428 (neg2 b26) (neg2 b27) (neg2 b35)
  have b95 : v 95 := u2x1 h.g14.c1216 (neg2 b253)
  have b379 : ¬ v 379 := u10x0 (d14595 v h) (neg2 b378) (neg2 b63) b9 b37 (neg2 b21) b7 b59 b33 (neg2 b20)
  have b281 : ¬ v 281 := u12x0 (d14915 v h) b34 (neg2 b95) b576 b584 b4 (neg2 b36) b544 (neg2 b20) b583 b18 (neg2 b69)
  have b78 : ¬ v 78 := u2x1 h.g29.c2529 b379
  have b83 : ¬ v 83 := u2x1 h.g29.c2534 b379
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b99 : v 99 := u14x0 (d14611 v h) b78 (neg2 b75) (neg2 b74) (neg2 b73) (neg2 b35) (neg2 b29) (neg2 b36) (neg2 b27) (neg2 b21) b18 (neg2 b20) b92 b148
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b414 : v 414 := u6x1 (d13723 v h) b413 (neg2 b378) b7 (neg2 b137) (neg2 b69)
  have b334 : ¬ v 334 := u3x0 h.g19.c1745 (neg2 b99) b4
  have b329 : ¬ v 329 := u7x4 (d10071 v h) b4 (neg2 b85) b334 b331 b333 b330
  exact u2x2 h.g24.c2190 (neg2 b414) b329

theorem d15067 (v : Nat → Prop) (h : Inputs v) : v 208 ∨ v 4 ∨ ¬ v 35 ∨ ¬ v 29 ∨ ¬ v 36 ∨ ¬ v 21 ∨ v 10 ∨ v 92 ∨ ¬ v 27 ∨ ¬ v 61 ∨ ¬ v 20 ∨ ¬ v 62 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : ¬ v 208 := fun z => rejected (Or.inl z)
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b330 : ¬ v 330 := u2x0 h.g19.c1710 (neg2 b62)
  have b282 : ¬ v 282 := u2x0 h.g15.c1338 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b34 : v 34 := u10x2 (d14437 v h) b243 b4 (neg2 b36) b10 b18 (neg2 b61) (neg2 b20) b92 (neg2 b69)
  have b78 : v 78 := u14x1 (d14611 v h) b99 (neg2 b75) (neg2 b74) (neg2 b73) (neg2 b35) (neg2 b29) (neg2 b36) (neg2 b27) (neg2 b21) b18 (neg2 b20) b92 b148
  have b26 : ¬ v 26 := u4x0 h.g5.c428 (neg2 b27) (neg2 b34) (neg2 b35)
  exact u9x9 (d14246 v h) (neg2 b101) (neg2 b78) b26 b4 (neg2 b85) b333 b285 b330 b282

theorem d15068 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 508 ∨ ¬ v 29 ∨ ¬ v 36 ∨ ¬ v 21 ∨ v 10 ∨ ¬ v 444 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b584 : ¬ v 584 := u3x0 h.g36.c3144 (neg2 b63) b37
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b35 : v 35 := u3x2 h.g29.c2555 (neg2 b508) (neg2 b61)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b25 : v 25 := u6x0 (d15065 v h) (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b6 : ¬ v 6 := u4x1 h.g2.c198 (neg2 b3) (neg2 b25) (neg2 b27)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b544 : ¬ v 544 := u3x0 h.g31.c2722 (neg2 b61) b6
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b583 : ¬ v 583 := u2x0 (d8439 v h) b33
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b283 : ¬ v 283 := u7x0 (d8814 v h) b10 b4 b136 (neg2 b29) (neg2 b61) b6
  have b378 : v 378 := u14x1 (d14892 v h) (neg2 b508) b283 b92 (neg2 b29) b4 (neg2 b61) (neg2 b36) (neg2 b21) b373 (neg2 b20) (neg2 b476) b18 (neg2 b69)
  have b579 : ¬ v 579 := u3x0 h.g35.c3093 (neg2 b378) b28
  have b8 : v 8 := u13x7 (d14917 v h) (neg2 b35) (neg2 b378) b6 (neg2 b29) b4 (neg2 b27) (neg2 b36) (neg2 b21) (neg2 b20) (neg2 b62) b18 (neg2 b69)
  have b208 : v 208 := u14x0 (d15067 v h) b4 (neg2 b35) (neg2 b29) (neg2 b36) (neg2 b21) b10 b92 (neg2 b27) (neg2 b61) (neg2 b20) (neg2 b62) b18 (neg2 b69)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b91 : ¬ v 91 := u5x0 (d14924 v h) (neg2 b35) (neg2 b208) (neg2 b36) (neg2 b173)
  have b118 : ¬ v 118 := u2x0 h.g8.c679 (neg2 b94)
  have b254 : ¬ v 254 := u16x0 (d14987 v h) b576 b544 (neg2 b94) (neg2 b36) (neg2 b35) b158 b92 (neg2 b29) b4 (neg2 b21) b579 (neg2 b20) (neg2 b62) b18 (neg2 b69)
  have b7 : v 7 := u21x1 (d15066 v h) (neg2 b94) (neg2 b378) b4 (neg2 b35) b81 (neg2 b63) b576 (neg2 b29) (neg2 b36) (neg2 b21) b10 b544 b92 (neg2 b27) b59 (neg2 b20) (neg2 b62) b33 b18 (neg2 b69)
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b253 : v 253 := u6x5 (d9884 v h) b81 (neg2 b72) b254 b10 b252
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b14 : v 14 := u2x1 h.g14.c1218 (neg2 b253)
  have b95 : v 95 := u2x1 h.g14.c1216 (neg2 b253)
  have b243 : v 243 := u10x0 (d14437 v h) b4 b34 (neg2 b36) b10 b18 (neg2 b61) (neg2 b20) b92 (neg2 b69)
  have b13 : ¬ v 13 := u4x1 h.g0.c21 (neg2 b7) (neg2 b8) (neg2 b14)
  have b281 : ¬ v 281 := u12x0 (d14915 v h) b34 (neg2 b95) b576 b584 b4 (neg2 b36) b544 (neg2 b20) b583 b18 (neg2 b69)
  have b98 : ¬ v 98 := u7x1 (d14986 v h) b13 b79 (neg2 b36) (neg2 b35) (neg2 b476) (neg2 b84)
  have b58 : ¬ v 58 := u8x1 (d14458 v h) b281 (neg2 b243) (neg2 b63) b10 (neg2 b61) b6 (neg2 b69)
  exact u15x15 (d13431 v h) b98 b58 b17 (neg2 b20) (neg2 b21) b113 (neg2 b27) (neg2 b35) (neg2 b29) b118 (neg2 b36) b123 (neg2 b75) (neg2 b74) (neg2 b73)

theorem d15069 (v : Nat → Prop) (h : Inputs v) : v 102 ∨ v 9 ∨ ¬ v 4 ∨ v 81 ∨ v 10 ∨ ¬ v 62 ∨ v 252 ∨ ¬ v 2 ∨ v 247 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : ¬ v 102 := fun z => rejected (Or.inl z)
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b249 : ¬ v 249 := u2x0 h.g13.c1205 b102
  have b254 : ¬ v 254 := u2x0 h.g14.c1219 b102
  have b248 : v 248 := u6x2 (d9880 v h) b81 (neg2 b57) b249 b9 b247
  have b253 : v 253 := u6x5 (d9884 v h) b81 (neg2 b72) b254 b10 b252
  have b13 : v 13 := u2x1 h.g13.c1204 (neg2 b248)
  have b14 : v 14 := u2x1 h.g14.c1218 (neg2 b253)
  exact u4x4 h.g0.c12 (neg2 b2) (neg2 b13) (neg2 b4) (neg2 b14)

theorem d15070 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ ¬ v 208 ∨ v 1 ∨ ¬ v 4 ∨ ¬ v 35 ∨ ¬ v 29 ∨ ¬ v 36 ∨ ¬ v 21 ∨ v 6 ∨ ¬ v 27 ∨ v 79 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ ¬ v 2 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b91 : ¬ v 91 := u5x0 (d14924 v h) (neg2 b35) (neg2 b208) (neg2 b36) (neg2 b173)
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b118 : ¬ v 118 := u2x0 h.g8.c679 (neg2 b94)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b58 : ¬ v 58 := u8x1 (d14220 v h) b1 b328 b280 b279 b327 (neg2 b62) (neg2 b84)
  have b98 : v 98 := u15x0 (d13431 v h) b58 b17 (neg2 b20) (neg2 b21) b113 (neg2 b27) (neg2 b35) (neg2 b29) b118 (neg2 b36) b123 (neg2 b75) (neg2 b74) (neg2 b73)
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b13 : v 13 := u7x0 (d14986 v h) (neg2 b98) b79 (neg2 b36) (neg2 b35) (neg2 b476) (neg2 b84)
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b14 : ¬ v 14 := u4x3 h.g0.c12 (neg2 b2) (neg2 b13) (neg2 b4)
  have b22 : ¬ v 22 := u4x1 h.g4.c356 (neg2 b20) (neg2 b36) (neg2 b38)
  have b183 : ¬ v 183 := u2x0 h.g11.c942 b14
  have b112 : ¬ v 112 := u2x0 h.g7.c663 b22
  have b184 : v 184 := u6x2 (d9836 v h) b79 (neg2 b72) b183 b182 b6
  have b114 : v 114 := u6x2 (d9788 v h) b58 (neg2 b73) b113 b17 b112
  have b100 : v 100 := u2x1 h.g11.c943 (neg2 b184)
  exact u2x2 h.g7.c668 (neg2 b114) (neg2 b100)

theorem d15071 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ ¬ v 4 ∨ ¬ v 35 ∨ v 81 ∨ ¬ v 29 ∨ ¬ v 36 ∨ ¬ v 21 ∨ v 10 ∨ v 6 ∨ v 59 ∨ v 79 ∨ ¬ v 61 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 138 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b324 : ¬ v 324 := u2x0 h.g19.c1665 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b91 : ¬ v 91 := u5x0 (d14924 v h) (neg2 b35) (neg2 b208) (neg2 b36) (neg2 b173)
  have b118 : ¬ v 118 := u2x0 h.g8.c679 (neg2 b94)
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b102 : ¬ v 102 := u16x0 (d15070 v h) (neg2 b208) b1 (neg2 b4) (neg2 b35) (neg2 b29) (neg2 b36) (neg2 b21) b6 (neg2 b27) b79 (neg2 b20) (neg2 b476) b33 (neg2 b2) (neg2 b69)
  have b254 : ¬ v 254 := u2x0 h.g14.c1219 b102
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b9 : v 9 := u9x1 (d15069 v h) b102 (neg2 b4) b81 b10 (neg2 b62) b252 (neg2 b2) b247
  have b253 : v 253 := u6x5 (d9884 v h) b81 (neg2 b72) b254 b10 b252
  have b5 : ¬ v 5 := u4x1 (d4744 v h) (neg2 b243) (neg2 b9) (neg2 b173)
  have b14 : v 14 := u2x1 h.g14.c1218 (neg2 b253)
  have b13 : ¬ v 13 := u4x1 h.g0.c12 (neg2 b2) (neg2 b4) (neg2 b14)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b98 : ¬ v 98 := u7x1 (d14986 v h) b13 b79 (neg2 b36) (neg2 b35) (neg2 b476) (neg2 b84)
  have b179 : v 179 := u6x2 (d9832 v h) b79 (neg2 b57) b177 b5 b178
  have b58 : v 58 := u15x1 (d13431 v h) b98 b17 (neg2 b20) (neg2 b21) b113 (neg2 b27) (neg2 b35) (neg2 b29) b118 (neg2 b36) b123 (neg2 b75) (neg2 b74) (neg2 b73)
  have b100 : v 100 := u2x1 h.g10.c929 (neg2 b179)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b328 : v 328 := u17x0 (d14260 v h) b1 (neg2 b58) b59 (neg2 b61) (neg2 b29) (neg2 b27) (neg2 b36) b327 (neg2 b21) (neg2 b378) (neg2 b35) (neg2 b137) (neg2 b20) b324 b5 (neg2 b69)
  exact u3x3 h.g19.c1701 (neg2 b328) (neg2 b100) b17

theorem d15072 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 29 ∨ ¬ v 36 ∨ ¬ v 21 ∨ v 10 ∨ ¬ v 444 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b25 : v 25 := u6x0 (d15065 v h) (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b6 : ¬ v 6 := u4x1 h.g2.c198 (neg2 b3) (neg2 b25) (neg2 b27)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b35 : v 35 := u3x2 h.g29.c2555 (neg2 b508) (neg2 b61)
  have b4 : v 4 := u12x0 (d15068 v h) (neg2 b508) (neg2 b29) (neg2 b36) (neg2 b21) b10 (neg2 b444) (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b208 : ¬ v 208 := u17x0 (d15071 v h) (neg2 b4) (neg2 b35) b81 (neg2 b29) (neg2 b36) (neg2 b21) b10 b6 b59 b79 (neg2 b61) (neg2 b20) (neg2 b476) b33 b138 (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b98 : ¬ v 98 := u5x0 (d14967 v h) b208 (neg2 b21) (neg2 b20) (neg2 b69)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b124 : ¬ v 124 := u2x0 h.g8.c695 b98
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b58 : ¬ v 58 := u8x1 (d14220 v h) b1 b328 b280 b279 b327 (neg2 b62) (neg2 b84)
  have b7 : v 7 := u13x0 (d15048 v h) b208 (neg2 b36) b10 b58 (neg2 b4) b81 b124 (neg2 b20) (neg2 b476) b33 b138 (neg2 b69)
  have b5 : ¬ v 5 := u4x0 h.g1.c98 (neg2 b7) (neg2 b35) (neg2 b36)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  exact u15x15 (d13431 v h) b98 b58 b17 (neg2 b20) (neg2 b21) b113 (neg2 b27) (neg2 b35) (neg2 b29) b118 (neg2 b36) b123 (neg2 b75) (neg2 b74) (neg2 b73)

theorem d15073 (v : Nat → Prop) (h : Inputs v) : v 102 ∨ v 58 ∨ v 78 ∨ v 9 ∨ ¬ v 63 ∨ v 81 ∨ v 123 ∨ v 118 ∨ v 508 ∨ v 540 ∨ ¬ v 29 ∨ ¬ v 36 ∨ ¬ v 21 ∨ v 10 ∨ ¬ v 27 ∨ ¬ v 61 ∨ ¬ v 20 ∨ ¬ v 62 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : ¬ v 102 := fun z => rejected (Or.inl z)
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b584 : ¬ v 584 := u3x0 h.g36.c3144 (neg2 b63) b37
  have b301 : ¬ v 301 := u2x0 h.g17.c1485 (neg2 b63)
  have b349 : ¬ v 349 := u2x0 h.g21.c1857 (neg2 b63)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b249 : ¬ v 249 := u2x0 h.g13.c1205 b102
  have b254 : ¬ v 254 := u2x0 h.g14.c1219 b102
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b248 : v 248 := u6x2 (d9880 v h) b81 (neg2 b57) b249 b9 b247
  have b253 : v 253 := u6x5 (d9884 v h) b81 (neg2 b72) b254 b10 b252
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b13 : v 13 := u2x1 h.g13.c1204 (neg2 b248)
  have b14 : v 14 := u2x1 h.g14.c1218 (neg2 b253)
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b1 : ¬ v 1 := u4x0 h.g0.c6 (neg2 b13) (neg2 b3) (neg2 b14)
  have b98 : v 98 := u15x0 (d13431 v h) b58 b17 (neg2 b20) (neg2 b21) b113 (neg2 b27) (neg2 b35) (neg2 b29) b118 (neg2 b36) b123 (neg2 b75) (neg2 b74) (neg2 b73)
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  exact u18x18 (d14474 v h) (neg2 b98) b9 b18 b584 b37 (neg2 b36) b540 b10 b508 b349 b301 b78 b539 (neg2 b61) b33 (neg2 b20) (neg2 b85) (neg2 b69)

theorem d15074 (v : Nat → Prop) (h : Inputs v) : v 9 ∨ ¬ v 63 ∨ v 81 ∨ v 123 ∨ v 7 ∨ v 118 ∨ v 4 ∨ v 508 ∨ v 540 ∨ ¬ v 380 ∨ ¬ v 29 ∨ ¬ v 36 ∨ ¬ v 21 ∨ v 10 ∨ ¬ v 27 ∨ ¬ v 444 ∨ ¬ v 25 ∨ ¬ v 20 ∨ ¬ v 62 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : ¬ v 9 := fun z => rejected (Or.inl z)
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b380 : v 380 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b6 : ¬ v 6 := u4x1 h.g2.c198 (neg2 b3) (neg2 b25) (neg2 b27)
  have b544 : ¬ v 544 := u3x0 h.g31.c2722 (neg2 b61) b6
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b324 : ¬ v 324 := u2x0 h.g19.c1665 (neg2 b62)
  have b276 : ¬ v 276 := u2x0 h.g14.c1293 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b197 : ¬ v 197 := u2x0 h.g11.c979 b86
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b379 : ¬ v 379 := u10x2 (d14993 v h) b544 b508 b9 b4 b10 b373 b507 (neg2 b137) (neg2 b69)
  have b82 : ¬ v 82 := u2x1 h.g29.c2533 b379
  have b78 : ¬ v 78 := u2x1 h.g29.c2529 b379
  have b58 : ¬ v 58 := u2x1 h.g29.c2528 b379
  have b83 : ¬ v 83 := u2x1 h.g29.c2534 b379
  have b277 : ¬ v 277 := u2x0 h.g15.c1304 b82
  have b325 : ¬ v 325 := u2x0 h.g19.c1676 b83
  have b102 : v 102 := u21x0 (d15073 v h) b58 b78 b9 (neg2 b63) b81 b123 b118 b508 b540 (neg2 b29) (neg2 b36) (neg2 b21) b10 (neg2 b27) (neg2 b61) (neg2 b20) (neg2 b62) b33 b18 (neg2 b69)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b275 : ¬ v 275 := u8x0 (d12104 v h) (neg2 b2) (neg2 b137) b279 (neg2 b69) b280 b276 b277
  have b323 : ¬ v 323 := u7x0 (d12103 v h) (neg2 b137) b327 (neg2 b69) b328 b324 b325
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b401 : ¬ v 401 := u2x0 h.g24.c2120 b275
  have b402 : ¬ v 402 := u2x0 h.g24.c2123 b323
  have b22 : ¬ v 22 := u4x1 h.g4.c356 (neg2 b20) (neg2 b36) (neg2 b38)
  have b11 : v 11 := u5x2 (d9722 v h) b59 (neg2 b380) b401 b402
  have b112 : ¬ v 112 := u2x0 h.g7.c663 b22
  have b34 : ¬ v 34 := u4x2 h.g1.c95 (neg2 b2) (neg2 b11) (neg2 b38)
  have b114 : v 114 := u6x2 (d9788 v h) b58 (neg2 b73) b113 b17 b112
  have b243 : v 243 := u10x0 (d14437 v h) b4 b34 (neg2 b36) b10 b18 (neg2 b61) (neg2 b20) b92 (neg2 b69)
  have b24 : v 24 := u2x1 h.g7.c669 (neg2 b114)
  have b26 : ¬ v 26 := u20x6 (d12161 v h) (neg2 b114) (neg2 b173) b197 b192 (neg2 b3) b4 (neg2 b85) b207 b177 (neg2 b25) (neg2 b2) b18 (neg2 b11) (neg2 b38) (neg2 b36) (neg2 b93) b7 (neg2 b20) (neg2 b444)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b32 : ¬ v 32 := u4x3 h.g4.c333 (neg2 b21) (neg2 b24) (neg2 b29)
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b154 : ¬ v 154 := u2x0 h.g9.c821 b32
  exact u9x9 (d14553 v h) b78 (neg2 b35) b26 b34 b154 b159 (neg2 b27) (neg2 b62) b92

theorem d15075 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 123 ∨ ¬ v 94 ∨ v 4 ∨ v 576 ∨ ¬ v 380 ∨ ¬ v 29 ∨ ¬ v 36 ∨ ¬ v 21 ∨ v 10 ∨ v 544 ∨ v 6 ∨ v 373 ∨ ¬ v 27 ∨ v 79 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inl z))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b380 : v 380 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b118 : ¬ v 118 := u2x0 h.g8.c679 (neg2 b94)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b543 : ¬ v 543 := u3x0 h.g31.c2712 (neg2 b376) b4
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b580 : ¬ v 580 := u3x0 h.g35.c3102 (neg2 b62) b28
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b579 : ¬ v 579 := u3x0 h.g35.c3091 (neg2 b376) b26
  have b281 : ¬ v 281 := u15x0 (d14459 v h) (neg2 b94) b4 b543 b576 b580 (neg2 b29) (neg2 b21) b26 b575 b18 b544 b579 (neg2 b85) (neg2 b93)
  have b411 : v 411 := u12x2 (d14900 v h) b26 (neg2 b94) b576 b580 (neg2 b29) b4 b544 (neg2 b21) b579 b18 (neg2 b69)
  have b58 : ¬ v 58 := u7x1 (d14989 v h) b281 (neg2 b27) b6 (neg2 b29) b10 b60
  have b78 : ¬ v 78 := u2x1 h.g24.c2160 (neg2 b411)
  have b375 : ¬ v 375 := u4x2 h.g40.c3561 (neg2 b69) (neg2 b137) (neg2 b411)
  have b374 : ¬ v 374 := u4x2 h.g40.c3560 (neg2 b69) (neg2 b137) (neg2 b411)
  have b12 : v 12 := u3x2 h.g24.c2170 (neg2 b411) (neg2 b380)
  have b99 : v 99 := u10x0 (d13384 v h) b78 b18 b26 (neg2 b21) b148 (neg2 b29) b153 (neg2 b74) (neg2 b73)
  have b11 : v 11 := u5x0 (d10303 v h) (neg2 b380) b374 b375 b373
  have b184 : ¬ v 184 := u2x0 h.g11.c944 (neg2 b99)
  have b243 : v 243 := u5x2 (d10005 v h) (neg2 b99) b10 b242 b241
  have b183 : v 183 := u6x3 (d9836 v h) b79 (neg2 b72) b184 b182 b6
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b13 : ¬ v 13 := u4x1 h.g0.c26 (neg2 b11) (neg2 b12) (neg2 b14)
  have b98 : v 98 := u15x0 (d13431 v h) b58 b17 (neg2 b20) (neg2 b21) b113 (neg2 b27) (neg2 b35) (neg2 b29) b118 (neg2 b36) b123 (neg2 b75) (neg2 b74) (neg2 b73)
  exact u7x7 (d14986 v h) b13 (neg2 b98) b79 (neg2 b36) (neg2 b35) (neg2 b476) (neg2 b84)

theorem d15076 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 208 ∨ v 4 ∨ ¬ v 29 ∨ ¬ v 36 ∨ ¬ v 21 ∨ v 10 ∨ ¬ v 444 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b118 : ¬ v 118 := u2x0 h.g8.c679 (neg2 b94)
  have b508 : ¬ v 508 := u11x0 (d15072 v h) (neg2 b29) (neg2 b36) (neg2 b21) b10 (neg2 b444) (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b64 : ¬ v 64 := u5x0 (d14913 v h) (neg2 b29) (neg2 b444) (neg2 b21) (neg2 b476)
  have b540 : ¬ v 540 := u2x0 h.g31.c2677 b64
  have b380 : v 380 := u2x0 h.g30.c2653 b64
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b25 : v 25 := u6x0 (d15065 v h) (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b6 : ¬ v 6 := u4x1 h.g2.c198 (neg2 b3) (neg2 b25) (neg2 b27)
  have b544 : ¬ v 544 := u3x0 h.g31.c2722 (neg2 b61) b6
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b91 : ¬ v 91 := u3x1 h.g12.c1044 (neg2 b208) b7
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b26 : v 26 := u19x0 (d15075 v h) b123 (neg2 b94) b4 b576 (neg2 b380) (neg2 b29) (neg2 b36) (neg2 b21) b10 b544 b6 b373 (neg2 b27) b79 (neg2 b20) (neg2 b476) b18 (neg2 b69)
  have b1 : ¬ v 1 := u4x0 h.g0.c57 (neg2 b2) (neg2 b25) (neg2 b26)
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b379 : ¬ v 379 := u10x2 (d14993 v h) b544 b508 b9 b4 b10 b373 b507 (neg2 b137) (neg2 b69)
  have b63 : v 63 := u7x0 (d13534 v h) b33 b9 b540 b373 b1 (neg2 b84)
  have b81 : v 81 := u22x2 (d15074 v h) b9 (neg2 b63) b123 b7 b118 b4 b508 b540 (neg2 b380) (neg2 b29) (neg2 b36) (neg2 b21) b10 (neg2 b27) (neg2 b444) (neg2 b25) (neg2 b20) (neg2 b62) b33 b18 (neg2 b69)
  exact u2x2 h.g29.c2532 b379 (neg2 b81)

theorem d15077 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ v 4 ∨ ¬ v 29 ∨ ¬ v 36 ∨ ¬ v 21 ∨ v 10 ∨ ¬ v 444 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b508 : ¬ v 508 := u11x0 (d15072 v h) (neg2 b29) (neg2 b36) (neg2 b21) b10 (neg2 b444) (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b64 : ¬ v 64 := u5x0 (d14913 v h) (neg2 b29) (neg2 b444) (neg2 b21) (neg2 b476)
  have b540 : ¬ v 540 := u2x0 h.g31.c2677 b64
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b25 : v 25 := u6x0 (d15065 v h) (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b6 : ¬ v 6 := u4x1 h.g2.c198 (neg2 b3) (neg2 b25) (neg2 b27)
  have b544 : ¬ v 544 := u3x0 h.g31.c2722 (neg2 b61) b6
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b118 : ¬ v 118 := u2x0 h.g8.c679 (neg2 b94)
  have b7 : v 7 := u13x0 (d15076 v h) (neg2 b208) b4 (neg2 b29) (neg2 b36) (neg2 b21) b10 (neg2 b444) (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  have b243 : v 243 := u10x0 (d14437 v h) b4 b34 (neg2 b36) b10 b18 (neg2 b61) (neg2 b20) b92 (neg2 b69)
  have b379 : ¬ v 379 := u10x2 (d14993 v h) b544 b508 b9 b4 b10 b373 b507 (neg2 b137) (neg2 b69)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b78 : ¬ v 78 := u2x1 h.g29.c2529 b379
  have b58 : ¬ v 58 := u2x1 h.g29.c2528 b379
  have b81 : ¬ v 81 := u2x1 h.g29.c2532 b379
  have b123 : ¬ v 123 := u2x0 h.g8.c693 (neg2 b95)
  have b303 : ¬ v 303 := u3x0 h.g17.c1504 (neg2 b95) b37
  have b351 : ¬ v 351 := u3x0 h.g21.c1876 (neg2 b95) b37
  have b349 : ¬ v 349 := u2x0 h.g21.c1857 (neg2 b63)
  have b301 : ¬ v 301 := u2x0 h.g17.c1485 (neg2 b63)
  have b102 : v 102 := u21x0 (d15073 v h) b58 b78 b9 (neg2 b63) b81 b123 b118 b508 b540 (neg2 b29) (neg2 b36) (neg2 b21) b10 (neg2 b27) (neg2 b61) (neg2 b20) (neg2 b62) b33 b18 (neg2 b69)
  exact u11x11 (d14503 v h) b37 b303 b351 (neg2 b102) b508 b301 b349 b10 (neg2 b61) b507 (neg2 b85)

theorem d15078 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 29 ∨ ¬ v 36 ∨ ¬ v 21 ∨ v 10 ∨ ¬ v 444 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b25 : v 25 := u6x0 (d15065 v h) (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b6 : ¬ v 6 := u4x1 h.g2.c198 (neg2 b3) (neg2 b25) (neg2 b27)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b330 : ¬ v 330 := u2x0 h.g19.c1710 (neg2 b62)
  have b282 : ¬ v 282 := u2x0 h.g15.c1338 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b208 : ¬ v 208 := u12x0 (d15077 v h) b4 (neg2 b29) (neg2 b36) (neg2 b21) b10 (neg2 b444) (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b98 : ¬ v 98 := u5x0 (d14967 v h) b208 (neg2 b21) (neg2 b20) (neg2 b69)
  have b35 : ¬ v 35 := u14x2 (d15067 v h) b208 b4 (neg2 b29) (neg2 b36) (neg2 b21) b10 b92 (neg2 b27) (neg2 b61) (neg2 b20) (neg2 b62) b18 (neg2 b69)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b34 : v 34 := u10x2 (d14437 v h) b243 b4 (neg2 b36) b10 b18 (neg2 b61) (neg2 b20) b92 (neg2 b69)
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b124 : ¬ v 124 := u2x0 h.g8.c695 b98
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b193 : v 193 := u5x1 (d8224 v h) b35 b172 b192 (neg2 b444)
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b7 : ¬ v 7 := u4x1 h.g1.c93 (neg2 b2) (neg2 b34) (neg2 b36)
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b81 : ¬ v 81 := u8x0 (d15040 v h) b328 b280 b373 (neg2 b62) b33 b138 (neg2 b69)
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b13 : ¬ v 13 := u4x1 h.g1.c96 (neg2 b2) (neg2 b34) (neg2 b39)
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b214 : v 214 := u6x5 (d9856 v h) b80 (neg2 b57) b7 b213 b212
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b1 : ¬ v 1 := u4x0 h.g0.c7 (neg2 b15) (neg2 b3) (neg2 b16)
  have b58 : ¬ v 58 := u8x1 (d14220 v h) b1 b328 b280 b279 b327 (neg2 b62) (neg2 b84)
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  have b123 : v 123 := u6x4 (d9796 v h) b58 (neg2 b75) b124 b33 b122
  have b91 : v 91 := u2x1 h.g8.c692 (neg2 b123)
  have b5 : v 5 := u3x2 h.g10.c906 (neg2 b173) (neg2 b91)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b78 : v 78 := u10x1 (d13384 v h) b99 b18 b26 (neg2 b21) b148 (neg2 b29) b153 (neg2 b74) (neg2 b73)
  exact u9x9 (d14246 v h) (neg2 b101) (neg2 b78) b26 b4 (neg2 b85) b333 b285 b330 b282

theorem d15079 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 123 ∨ v 7 ∨ v 26 ∨ v 508 ∨ ¬ v 29 ∨ ¬ v 36 ∨ ¬ v 21 ∨ v 10 ∨ v 153 ∨ ¬ v 444 ∨ ¬ v 20 ∨ ¬ v 62 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b378 : ¬ v 378 := u14x1 (d14453 v h) b35 (neg2 b36) b7 b508 (neg2 b21) b123 b192 b59 (neg2 b444) b33 (neg2 b20) b172 (neg2 b69)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b78 : ¬ v 78 := u2x1 h.g27.c2403 b378
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  exact u10x10 (d13384 v h) b99 b78 b18 b26 (neg2 b21) b148 (neg2 b29) b153 (neg2 b74) (neg2 b73)

theorem d15080 (v : Nat → Prop) (h : Inputs v) : ¬ v 98 ∨ ¬ v 81 ∨ v 1 ∨ v 373 ∨ ¬ v 62 ∨ v 33 ∨ v 138 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b98 : v 98 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b328 : ¬ v 328 := u3x0 h.g19.c1699 (neg2 b98) b1
  have b280 : ¬ v 280 := u3x0 h.g15.c1327 (neg2 b98) b1
  exact u8x8 (d15040 v h) (neg2 b81) b328 b280 b373 (neg2 b62) b33 b138 (neg2 b69)

theorem d15082 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 208 ∨ ¬ v 29 ∨ ¬ v 36 ∨ ¬ v 21 ∨ v 10 ∨ ¬ v 444 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b118 : ¬ v 118 := u2x0 h.g8.c679 (neg2 b94)
  have b25 : v 25 := u6x0 (d15065 v h) (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b4 : v 4 := u11x0 (d15078 v h) (neg2 b29) (neg2 b36) (neg2 b21) b10 (neg2 b444) (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b26 : ¬ v 26 := u4x3 h.g2.c197 (neg2 b3) (neg2 b4) (neg2 b25)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b508 : ¬ v 508 := u11x0 (d15072 v h) (neg2 b29) (neg2 b36) (neg2 b21) b10 (neg2 b444) (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b64 : ¬ v 64 := u5x0 (d14913 v h) (neg2 b29) (neg2 b444) (neg2 b21) (neg2 b476)
  have b540 : ¬ v 540 := u2x0 h.g31.c2677 b64
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b6 : ¬ v 6 := u4x1 h.g2.c198 (neg2 b3) (neg2 b25) (neg2 b27)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b324 : ¬ v 324 := u2x0 h.g19.c1665 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b91 : ¬ v 91 := u3x1 h.g12.c1044 (neg2 b208) b7
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b35 : v 35 := u16x0 (d15079 v h) b123 b7 b26 b508 (neg2 b29) (neg2 b36) (neg2 b21) b10 b153 (neg2 b444) (neg2 b20) (neg2 b62) b33 b18 (neg2 b69)
  have b81 : v 81 := u17x3 (d15071 v h) (neg2 b208) (neg2 b4) (neg2 b35) (neg2 b29) (neg2 b36) (neg2 b21) b10 b6 b59 b79 (neg2 b61) (neg2 b20) (neg2 b476) b33 b138 (neg2 b69)
  have b102 : ¬ v 102 := u16x0 (d15070 v h) (neg2 b208) b1 (neg2 b4) (neg2 b35) (neg2 b29) (neg2 b36) (neg2 b21) b6 (neg2 b27) b79 (neg2 b20) (neg2 b476) b33 (neg2 b2) (neg2 b69)
  have b378 : v 378 := u2x0 h.g27.c2406 (neg2 b81)
  have b379 : v 379 := u2x0 h.g29.c2532 (neg2 b81)
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b9 : v 9 := u8x1 (d12961 v h) b33 (neg2 b379) b508 b540 b373 b1 (neg2 b84)
  have b5 : ¬ v 5 := u4x1 (d4744 v h) (neg2 b243) (neg2 b9) (neg2 b173)
  have b98 : ¬ v 98 := u8x0 (d15080 v h) (neg2 b81) b1 b373 (neg2 b62) b33 b138 (neg2 b69)
  have b58 : v 58 := u15x1 (d13431 v h) b98 b17 (neg2 b20) (neg2 b21) b113 (neg2 b27) (neg2 b35) (neg2 b29) b118 (neg2 b36) b123 (neg2 b75) (neg2 b74) (neg2 b73)
  have b328 : v 328 := u17x0 (d14260 v h) b1 (neg2 b58) b59 (neg2 b61) (neg2 b29) (neg2 b27) (neg2 b36) b327 (neg2 b21) (neg2 b378) (neg2 b35) (neg2 b137) (neg2 b20) b324 b5 (neg2 b69)
  have b100 : ¬ v 100 := u3x1 h.g19.c1701 (neg2 b328) b17
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b178 : v 178 := u6x5 (d9833 v h) (neg2 b58) (neg2 b57) b179 b177 b5
  have b183 : v 183 := u6x3 (d9836 v h) b79 (neg2 b72) b184 b182 b6
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  exact u4x4 h.g0.c12 (neg2 b2) (neg2 b13) (neg2 b4) (neg2 b14)

theorem d15083 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ ¬ v 29 ∨ ¬ v 36 ∨ ¬ v 21 ∨ v 10 ∨ ¬ v 444 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b25 : v 25 := u6x0 (d15065 v h) (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b4 : v 4 := u11x0 (d15078 v h) (neg2 b29) (neg2 b36) (neg2 b21) b10 (neg2 b444) (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b26 : ¬ v 26 := u4x3 h.g2.c197 (neg2 b3) (neg2 b4) (neg2 b25)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b508 : ¬ v 508 := u11x0 (d15072 v h) (neg2 b29) (neg2 b36) (neg2 b21) b10 (neg2 b444) (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b64 : ¬ v 64 := u5x0 (d14913 v h) (neg2 b29) (neg2 b444) (neg2 b21) (neg2 b476)
  have b540 : ¬ v 540 := u2x0 h.g31.c2677 b64
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b6 : ¬ v 6 := u4x1 h.g2.c198 (neg2 b3) (neg2 b25) (neg2 b27)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b7 : v 7 := u12x0 (d15082 v h) (neg2 b208) (neg2 b29) (neg2 b36) (neg2 b21) b10 (neg2 b444) (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  have b379 : ¬ v 379 := u8x2 (d12961 v h) b33 b9 b508 b540 b373 b1 (neg2 b84)
  have b78 : ¬ v 78 := u2x1 h.g29.c2529 b379
  have b81 : ¬ v 81 := u2x1 h.g29.c2532 b379
  have b99 : v 99 := u10x0 (d13384 v h) b78 b18 b26 (neg2 b21) b148 (neg2 b29) b153 (neg2 b74) (neg2 b73)
  have b35 : ¬ v 35 := u17x2 (d15071 v h) (neg2 b208) (neg2 b4) b81 (neg2 b29) (neg2 b36) (neg2 b21) b10 b6 b59 b79 (neg2 b61) (neg2 b20) (neg2 b476) b33 b138 (neg2 b69)
  have b243 : v 243 := u5x2 (d10005 v h) (neg2 b99) b10 b242 b241
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  exact u2x2 h.g13.c1181 (neg2 b243) b95

theorem d15084 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 36 ∨ ¬ v 21 ∨ v 10 ∨ ¬ v 444 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b25 : v 25 := u6x0 (d15065 v h) (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b6 : ¬ v 6 := u4x1 h.g2.c198 (neg2 b3) (neg2 b25) (neg2 b27)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b64 : ¬ v 64 := u5x0 (d14913 v h) (neg2 b29) (neg2 b444) (neg2 b21) (neg2 b476)
  have b540 : ¬ v 540 := u2x0 h.g31.c2677 b64
  have b508 : ¬ v 508 := u11x0 (d15072 v h) (neg2 b29) (neg2 b36) (neg2 b21) b10 (neg2 b444) (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b4 : v 4 := u11x0 (d15078 v h) (neg2 b29) (neg2 b36) (neg2 b21) b10 (neg2 b444) (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b26 : ¬ v 26 := u4x3 h.g2.c197 (neg2 b3) (neg2 b4) (neg2 b25)
  have b208 : ¬ v 208 := u11x0 (d15083 v h) (neg2 b29) (neg2 b36) (neg2 b21) b10 (neg2 b444) (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b98 : ¬ v 98 := u5x0 (d14967 v h) b208 (neg2 b21) (neg2 b20) (neg2 b69)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b124 : ¬ v 124 := u2x0 h.g8.c695 b98
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b78 : v 78 := u10x1 (d13384 v h) b99 b18 b26 (neg2 b21) b148 (neg2 b29) b153 (neg2 b74) (neg2 b73)
  have b58 : ¬ v 58 := u8x1 (d14220 v h) b1 b328 b280 b279 b327 (neg2 b62) (neg2 b84)
  have b81 : ¬ v 81 := u8x0 (d15040 v h) b328 b280 b373 (neg2 b62) b33 b138 (neg2 b69)
  have b379 : v 379 := u2x0 h.g29.c2529 (neg2 b78)
  have b7 : v 7 := u13x0 (d15048 v h) b208 (neg2 b36) b10 b58 (neg2 b4) b81 b124 (neg2 b20) (neg2 b476) b33 b138 (neg2 b69)
  have b9 : v 9 := u8x1 (d12961 v h) b33 (neg2 b379) b508 b540 b373 b1 (neg2 b84)
  exact u4x4 h.g0.c47 (neg2 b7) (neg2 b9) (neg2 b20) (neg2 b21)

theorem d15085 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 21 ∨ v 10 ∨ ¬ v 444 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b25 : v 25 := u6x0 (d15065 v h) (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b6 : ¬ v 6 := u4x1 h.g2.c198 (neg2 b3) (neg2 b25) (neg2 b27)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b262 : ¬ v 262 := u2x0 h.g14.c1241 b88
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b29 : ¬ v 29 := u10x0 (d15084 v h) (neg2 b36) (neg2 b21) b10 (neg2 b444) (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b63 : ¬ v 63 := u3x1 h.g27.c2430 (neg2 b476) b29
  have b208 : v 208 := u3x0 (d14252 v h) b29 (neg2 b69)
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b263 : ¬ v 263 := u2x0 h.g14.c1245 (neg2 b94)
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b351 : ¬ v 351 := u3x0 h.g21.c1875 (neg2 b94) b29
  have b303 : ¬ v 303 := u3x0 h.g17.c1503 (neg2 b94) b29
  have b101 : ¬ v 101 := u4x1 (d14810 v h) b29 (neg2 b94) b242
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b78 : ¬ v 78 := u10x0 (d15002 v h) b37 (neg2 b102) (neg2 b61) b303 b351 b508 b10 b507 (neg2 b85)
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b81 : ¬ v 81 := u8x0 (d15040 v h) b328 b280 b373 (neg2 b62) b33 b138 (neg2 b69)
  have b7 : ¬ v 7 := u11x2 (d14658 v h) (neg2 b62) b149 b78 (neg2 b36) b159 b18 (neg2 b20) (neg2 b2) b158 b148
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  have b95 : v 95 := u9x3 (d14823 v h) b81 b29 b10 b262 (neg2 b62) (neg2 b25) (neg2 b3) b252
  have b264 : v 264 := u6x2 (d9893 v h) b81 (neg2 b74) b262 b29 b263
  have b213 : v 213 := u6x3 (d9856 v h) b80 (neg2 b57) b7 b212 b214
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b123 : ¬ v 123 := u2x0 h.g8.c693 (neg2 b95)
  have b32 : v 32 := u2x1 h.g14.c1249 (neg2 b264)
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b16 : ¬ v 16 := u4x1 h.g2.c203 (neg2 b3) (neg2 b25) (neg2 b32)
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  have b184 : ¬ v 184 := u2x0 h.g11.c945 b16
  have b58 : v 58 := u6x0 (d9796 v h) (neg2 b75) b124 b33 b123 b122
  have b183 : v 183 := u6x3 (d9836 v h) b79 (neg2 b72) b184 b182 b6
  have b1 : v 1 := u8x0 (d14220 v h) (neg2 b58) b328 b280 b279 b327 (neg2 b62) (neg2 b84)
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  exact u4x4 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3) (neg2 b14)

theorem d15086 (v : Nat → Prop) (h : Inputs v) : v 9 ∨ ¬ v 38 ∨ v 4 ∨ ¬ v 380 ∨ ¬ v 16 ∨ v 81 ∨ v 149 ∨ v 328 ∨ v 280 ∨ ¬ v 102 ∨ v 248 ∨ v 612 ∨ v 508 ∨ ¬ v 21 ∨ v 10 ∨ v 544 ∨ v 59 ∨ ¬ v 62 ∨ v 507 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : ¬ v 9 := fun z => rejected (Or.inl z)
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b380 : v 380 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b248 : ¬ v 248 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b330 : ¬ v 330 := u2x0 h.g19.c1710 (neg2 b62)
  have b324 : ¬ v 324 := u2x0 h.g19.c1665 (neg2 b62)
  have b276 : ¬ v 276 := u2x0 h.g14.c1293 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b379 : ¬ v 379 := u10x2 (d14993 v h) b544 b508 b9 b4 b10 b373 b507 (neg2 b137) (neg2 b69)
  have b249 : v 249 := u6x3 (d9880 v h) b81 (neg2 b57) b248 b9 b247
  have b82 : ¬ v 82 := u2x1 h.g29.c2533 b379
  have b78 : ¬ v 78 := u2x1 h.g29.c2529 b379
  have b83 : ¬ v 83 := u2x1 h.g29.c2534 b379
  have b15 : v 15 := u2x1 h.g13.c1207 (neg2 b249)
  have b277 : ¬ v 277 := u2x0 h.g15.c1304 b82
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  have b325 : ¬ v 325 := u2x0 h.g19.c1676 b83
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b275 : ¬ v 275 := u8x0 (d12104 v h) (neg2 b2) (neg2 b137) b279 (neg2 b69) b280 b276 b277
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b323 : ¬ v 323 := u7x0 (d12103 v h) (neg2 b137) b327 (neg2 b69) b328 b324 b325
  have b401 : ¬ v 401 := u2x0 h.g24.c2120 b275
  have b37 : ¬ v 37 := u4x2 h.g4.c359 (neg2 b21) (neg2 b22) (neg2 b38)
  have b402 : ¬ v 402 := u2x0 h.g24.c2123 b323
  have b11 : v 11 := u5x2 (d9722 v h) b59 (neg2 b380) b401 b402
  have b34 : ¬ v 34 := u4x2 h.g1.c95 (neg2 b2) (neg2 b11) (neg2 b38)
  have b12 : ¬ v 12 := u4x2 h.g0.c27 (neg2 b11) (neg2 b15) (neg2 b16)
  have b281 : ¬ v 281 := u7x0 (d12167 v h) b37 b34 b507 (neg2 b102) b508 b612
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b411 : ¬ v 411 := u3x0 h.g24.c2170 (neg2 b380) b12
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b329 : ¬ v 329 := u7x4 (d10071 v h) b4 (neg2 b85) b334 b331 b333 b330
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  exact u2x2 h.g24.c2190 (neg2 b414) b329

theorem d15087 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 4 ∨ v 579 ∨ v 576 ∨ v 580 ∨ ¬ v 29 ∨ v 99 ∨ ¬ v 94 ∨ ¬ v 21 ∨ v 153 ∨ v 544 ∨ ¬ v 62 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b99 : ¬ v 99 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b78 : v 78 := u10x1 (d13384 v h) b99 b18 b26 (neg2 b21) b148 (neg2 b29) b153 (neg2 b74) (neg2 b73)
  have b411 : v 411 := u12x2 (d14900 v h) b26 (neg2 b94) b576 b580 (neg2 b29) b4 b544 (neg2 b21) b579 b18 (neg2 b69)
  exact u2x2 h.g24.c2160 (neg2 b411) (neg2 b78)

theorem d15088 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 579 ∨ v 58 ∨ v 576 ∨ ¬ v 380 ∨ v 580 ∨ ¬ v 16 ∨ ¬ v 29 ∨ v 99 ∨ ¬ v 102 ∨ v 248 ∨ ¬ v 94 ∨ v 612 ∨ v 508 ∨ ¬ v 21 ∨ v 10 ∨ v 153 ∨ v 544 ∨ ¬ v 27 ∨ v 59 ∨ ¬ v 62 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b380 : v 380 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b99 : ¬ v 99 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b248 : ¬ v 248 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b81 : ¬ v 81 := u8x0 (d15040 v h) b328 b280 b373 (neg2 b62) b33 b138 (neg2 b69)
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b26 : v 26 := u14x0 (d15087 v h) b4 b579 b576 b580 (neg2 b29) b99 (neg2 b94) (neg2 b21) b153 b544 (neg2 b62) b18 (neg2 b69)
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b38 : ¬ v 38 := u21x1 (d15086 v h) b9 b4 (neg2 b380) (neg2 b16) b81 b149 b328 b280 (neg2 b102) b248 b612 b508 (neg2 b21) b10 b544 b59 (neg2 b62) b507 b18 (neg2 b69)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  exact u6x6 (d9796 v h) b58 (neg2 b75) b124 b33 b123 b122

theorem d15089 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ v 10 ∨ ¬ v 444 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b25 : v 25 := u6x0 (d15065 v h) (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b6 : ¬ v 6 := u4x1 h.g2.c198 (neg2 b3) (neg2 b25) (neg2 b27)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b544 : ¬ v 544 := u3x0 h.g31.c2722 (neg2 b61) b6
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b262 : ¬ v 262 := u2x0 h.g14.c1241 b88
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b36 : ¬ v 36 := u9x0 (d15085 v h) (neg2 b21) b10 (neg2 b444) (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b508 : ¬ v 508 := u3x0 h.g29.c2556 (neg2 b62) b36
  have b612 : ¬ v 612 := u3x0 h.g39.c3440 (neg2 b62) b36
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b81 : ¬ v 81 := u8x0 (d15040 v h) b328 b280 b373 (neg2 b62) b33 b138 (neg2 b69)
  have b29 : v 29 := u9x1 (d14823 v h) b81 b10 b95 b262 (neg2 b62) (neg2 b25) (neg2 b3) b252
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b64 : ¬ v 64 := u5x0 (d14913 v h) (neg2 b29) (neg2 b444) (neg2 b21) (neg2 b476)
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b580 : ¬ v 580 := u3x0 h.g35.c3102 (neg2 b62) b28
  have b380 : v 380 := u2x0 h.g30.c2653 b64
  have b540 : ¬ v 540 := u2x0 h.g31.c2677 b64
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b32 : ¬ v 32 := u4x3 h.g2.c203 (neg2 b3) (neg2 b16) (neg2 b25)
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b58 : ¬ v 58 := u14x0 (d14294 v h) b32 b328 b280 (neg2 b16) (neg2 b61) b327 b279 (neg2 b94) b612 (neg2 b62) (neg2 b102) (neg2 b3) (neg2 b84)
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b579 : ¬ v 579 := u3x0 h.g35.c3096 (neg2 b382) b32
  have b4 : v 4 := u24x0 (d15088 v h) b579 b58 b576 (neg2 b380) b580 (neg2 b16) (neg2 b29) b99 (neg2 b102) b248 (neg2 b94) b612 b508 (neg2 b21) b10 b153 b544 (neg2 b27) b59 (neg2 b62) b33 b18 (neg2 b69)
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b87 : ¬ v 87 := u4x0 (d7132 v h) (neg2 b4) (neg2 b69) (neg2 b137)
  have b378 : v 378 := u14x0 (d14938 v h) b149 b328 b280 b253 b248 b10 (neg2 b380) (neg2 b4) (neg2 b21) b59 (neg2 b62) b18 (neg2 b69)
  have b15 : ¬ v 15 := u4x1 h.g0.c13 (neg2 b2) (neg2 b4) (neg2 b16)
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b365 : ¬ v 365 := u7x0 (d12670 v h) b540 (neg2 b382) b15 b59 b1 (neg2 b84)
  have b228 : v 228 := u6x5 (d9868 v h) b80 (neg2 b75) b36 b229 b227
  have b9 : v 9 := u6x4 (d9880 v h) b81 (neg2 b57) b248 b249 b247
  have b614 : ¬ v 614 := u2x0 h.g39.c3452 b365
  have b39 : v 39 := u2x1 h.g12.c1108 (neg2 b228)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b37 : v 37 := u9x4 (d12207 v h) b614 b373 (neg2 b378) b7 b33 b612 b508 (neg2 b102)
  have b213 : v 213 := u6x3 (d9856 v h) b80 (neg2 b57) b7 b212 b214
  have b13 : ¬ v 13 := u4x1 h.g1.c108 (neg2 b9) (neg2 b37) (neg2 b39)
  exact u2x2 h.g12.c1066 (neg2 b213) b13

theorem d15090 (v : Nat → Prop) (h : Inputs v) : v 10 ∨ ¬ v 444 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : ¬ v 10 := fun z => rejected (Or.inl z)
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b25 : v 25 := u6x0 (d15065 v h) (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b6 : ¬ v 6 := u4x1 h.g2.c198 (neg2 b3) (neg2 b25) (neg2 b27)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b21 : ¬ v 21 := u8x0 (d15089 v h) b10 (neg2 b444) (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b183 : v 183 := u6x3 (d9836 v h) b79 (neg2 b72) b184 b182 b6
  have b576 : v 576 := u8x1 (d15055 v h) b10 b508 (neg2 b379) b21 b507 b18 (neg2 b69)
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b31 : ¬ v 31 := u4x3 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b25)
  exact u3x3 h.g28.c2432 (neg2 b476) (neg2 b65) b31

theorem d15091 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ v 9 ∨ ¬ v 32 ∨ v 81 ∨ ¬ v 27 ∨ ¬ v 57 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b248 : ¬ v 248 := u2x0 h.g13.c1203 (neg2 b91)
  have b5 : v 5 := u3x2 h.g10.c906 (neg2 b173) (neg2 b91)
  have b249 : v 249 := u6x3 (d9880 v h) b81 (neg2 b57) b248 b9 b247
  have b15 : ¬ v 15 := u4x1 h.g0.c74 (neg2 b5) (neg2 b27) (neg2 b32)
  exact u2x2 h.g13.c1207 (neg2 b249) b15

theorem d15092 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ v 123 ∨ v 114 ∨ v 9 ∨ ¬ v 21 ∨ ¬ v 102 ∨ v 303 ∨ v 351 ∨ v 508 ∨ ¬ v 20 ∨ ¬ v 62 ∨ v 33 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inl z))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b303 : ¬ v 303 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b58 : ¬ v 58 := u10x0 (d14923 v h) b9 b352 b304 b303 b351 b508 (neg2 b62) b507 (neg2 b84)
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  exact u4x4 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36) (neg2 b38)

theorem d15093 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 14 ∨ ¬ v 32 ∨ v 81 ∨ v 214 ∨ v 303 ∨ v 351 ∨ v 243 ∨ v 63 ∨ ¬ v 10 ∨ v 373 ∨ ¬ v 61 ∨ ¬ v 25 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b303 : ¬ v 303 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b9 : ¬ v 9 := u8x0 (d14926 v h) (neg2 b14) b214 (neg2 b10) (neg2 b21) (neg2 b20) (neg2 b476) b212
  have b98 : ¬ v 98 := u5x0 (d10004 v h) b9 b243 b242 b241
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b91 : ¬ v 91 := u7x0 (d15091 v h) b9 (neg2 b32) b81 (neg2 b27) (neg2 b57) (neg2 b69)
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b36 : ¬ v 36 := u13x0 (d15092 v h) b123 b114 b9 (neg2 b21) (neg2 b102) b303 b351 b508 (neg2 b20) (neg2 b62) b33 (neg2 b69)
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b249 : v 249 := u6x3 (d9880 v h) b81 (neg2 b57) b248 b9 b247
  have b15 : v 15 := u2x1 h.g13.c1207 (neg2 b249)
  have b5 : ¬ v 5 := u4x0 h.g0.c74 (neg2 b15) (neg2 b27) (neg2 b32)
  have b1 : ¬ v 1 := u4x0 h.g0.c63 (neg2 b15) (neg2 b25) (neg2 b32)
  have b540 : ¬ v 540 := u3x0 h.g31.c2681 (neg2 b61) b5
  exact u7x7 (d13534 v h) b63 b33 b9 b540 b373 b1 (neg2 b84)

theorem d15094 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b25 : v 25 := u6x0 (d15065 v h) (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b262 : ¬ v 262 := u2x0 h.g14.c1241 b88
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b6 : ¬ v 6 := u4x1 h.g2.c198 (neg2 b3) (neg2 b25) (neg2 b27)
  have b10 : v 10 := u7x0 (d15090 v h) (neg2 b444) (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b29 : ¬ v 29 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b25)
  have b63 : ¬ v 63 := u3x1 h.g27.c2430 (neg2 b476) b29
  have b208 : v 208 := u3x0 (d14252 v h) b29 (neg2 b69)
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b263 : ¬ v 263 := u2x0 h.g14.c1245 (neg2 b94)
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b351 : ¬ v 351 := u3x0 h.g21.c1875 (neg2 b94) b29
  have b303 : ¬ v 303 := u3x0 h.g17.c1503 (neg2 b94) b29
  have b101 : ¬ v 101 := u4x1 (d14810 v h) b29 (neg2 b94) b242
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b81 : ¬ v 81 := u8x0 (d15040 v h) b328 b280 b373 (neg2 b62) b33 b138 (neg2 b69)
  have b264 : v 264 := u6x2 (d9893 v h) b81 (neg2 b74) b262 b29 b263
  have b32 : v 32 := u2x1 h.g14.c1249 (neg2 b264)
  have b16 : ¬ v 16 := u4x1 h.g2.c203 (neg2 b3) (neg2 b25) (neg2 b32)
  have b184 : ¬ v 184 := u2x0 h.g11.c945 b16
  have b183 : v 183 := u6x3 (d9836 v h) b79 (neg2 b72) b184 b182 b6
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b31 : ¬ v 31 := u4x3 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b25)
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  have b576 : ¬ v 576 := u2x0 h.g35.c3056 b65
  have b21 : ¬ v 21 := u17x0 (d15093 v h) (neg2 b14) (neg2 b32) b81 b214 b303 b351 b243 b63 (neg2 b10) b373 (neg2 b61) (neg2 b25) (neg2 b20) (neg2 b476) b33 (neg2 b69)
  have b259 : v 259 := u6x2 (d9888 v h) b81 (neg2 b73) b21 b257 b258
  have b13 : v 13 := u9x0 (d14471 v h) b576 (neg2 b381) b508 b21 b575 b59 b33 (neg2 b93)
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b9 : ¬ v 9 := u4x0 h.g0.c24 (neg2 b13) (neg2 b10) (neg2 b14)
  have b1 : ¬ v 1 := u4x0 h.g0.c6 (neg2 b13) (neg2 b3) (neg2 b14)
  have b98 : ¬ v 98 := u5x0 (d10004 v h) b9 b243 b242 b241
  have b58 : ¬ v 58 := u8x1 (d14220 v h) b1 b328 b280 b279 b327 (neg2 b62) (neg2 b84)
  have b540 : v 540 := u7x3 (d13534 v h) b63 b33 b9 b373 b1 (neg2 b84)
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b64 : v 64 := u2x1 h.g31.c2677 (neg2 b540)
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b30 : v 30 := u3x2 h.g28.c2431 (neg2 b476) (neg2 b64)
  exact u4x4 h.g4.c335 (neg2 b22) (neg2 b24) (neg2 b30) (neg2 b32)

theorem d15095 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ v 92 ∨ ¬ v 27 ∨ ¬ v 508 ∨ ¬ v 21 ∨ v 99 ∨ ¬ v 29 ∨ ¬ v 36 ∨ v 444 ∨ ¬ v 20 ∨ ¬ v 62 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b99 : ¬ v 99 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b35 : v 35 := u3x2 h.g29.c2555 (neg2 b508) (neg2 b61)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b78 : v 78 := u14x1 (d14611 v h) b99 (neg2 b75) (neg2 b74) (neg2 b73) (neg2 b35) (neg2 b29) (neg2 b36) (neg2 b27) (neg2 b21) b18 (neg2 b20) b92 b148
  have b411 : v 411 := u6x1 (d14728 v h) b19 b444 b576 b18 (neg2 b69)
  exact u2x2 h.g24.c2160 (neg2 b411) (neg2 b78)

theorem d15096 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 508 ∨ ¬ v 21 ∨ v 444 ∨ ¬ v 25 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b25) (neg2 b29)
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b544 : ¬ v 544 := u7x0 (d14994 v h) b149 (neg2 b29) (neg2 b21) (neg2 b476) b18 b148
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b6 : ¬ v 6 := u4x1 h.g2.c198 (neg2 b3) (neg2 b25) (neg2 b27)
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b61 : ¬ v 61 := u13x0 (d15095 v h) b92 (neg2 b27) (neg2 b508) (neg2 b21) b99 (neg2 b29) (neg2 b36) b444 (neg2 b20) (neg2 b62) b18 (neg2 b69)
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b411 : ¬ v 411 := u3x0 h.g24.c2167 (neg2 b377) b6
  have b4 : v 4 := u8x2 (d14960 v h) b6 (neg2 b377) b444 b544 (neg2 b85) b18 b60
  have b576 : v 576 := u6x3 (d14728 v h) b19 b411 b444 b18 (neg2 b69)
  have b26 : ¬ v 26 := u4x3 h.g2.c197 (neg2 b3) (neg2 b4) (neg2 b25)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b78 : v 78 := u10x1 (d13384 v h) b99 b18 b26 (neg2 b21) b148 (neg2 b29) b153 (neg2 b74) (neg2 b73)
  have b35 : ¬ v 35 := u5x3 (d14191 v h) (neg2 b65) (neg2 b27) (neg2 b508) (neg2 b476)
  have b289 : ¬ v 289 := u3x0 h.g16.c1397 (neg2 b78) b6
  have b337 : ¬ v 337 := u3x0 h.g20.c1769 (neg2 b78) b6
  have b292 : ¬ v 292 := u4x1 (d11424 v h) b35 (neg2 b173) b81
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  exact u12x12 (d5052 v h) (neg2 b85) b292 b340 b291 b339 b289 b337 b443 b336 b288 b444 b6

theorem d15097 (v : Nat → Prop) (h : Inputs v) : ¬ v 123 ∨ ¬ v 6 ∨ v 9 ∨ v 81 ∨ v 10 ∨ ¬ v 62 ∨ v 252 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b123 : v 123 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b91 : v 91 := u2x1 h.g8.c692 (neg2 b123)
  have b95 : ¬ v 95 := u2x1 h.g8.c693 (neg2 b123)
  have b248 : ¬ v 248 := u2x0 h.g13.c1203 (neg2 b91)
  have b5 : v 5 := u3x2 h.g10.c906 (neg2 b173) (neg2 b91)
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b249 : v 249 := u6x3 (d9880 v h) b81 (neg2 b57) b248 b9 b247
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b15 : v 15 := u2x1 h.g13.c1207 (neg2 b249)
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  exact u4x4 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6) (neg2 b16)

theorem d15098 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 123 ∨ v 114 ∨ v 124 ∨ ¬ v 36 ∨ ¬ v 20 ∨ ¬ v 62 ∨ v 33 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : ¬ v 58 := fun z => rejected (Or.inl z)
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inl z))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  exact u4x4 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36) (neg2 b38)

theorem d15099 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 9 ∨ ¬ v 508 ∨ ¬ v 21 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b25 : v 25 := u6x0 (d15065 v h) (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b444 : ¬ v 444 := u6x0 (d15094 v h) (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b27 : ¬ v 27 := u9x0 (d15096 v h) (neg2 b508) (neg2 b21) b444 (neg2 b25) (neg2 b20) (neg2 b476) b18 (neg2 b69)
  have b61 : ¬ v 61 := u3x1 h.g27.c2429 (neg2 b476) b27
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b59 : ¬ v 59 := u3x1 h.g29.c2553 (neg2 b508) b33
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b98 : ¬ v 98 := u5x0 (d14967 v h) b208 (neg2 b21) (neg2 b20) (neg2 b69)
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b25) (neg2 b29)
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b544 : ¬ v 544 := u7x0 (d14994 v h) b149 (neg2 b29) (neg2 b21) (neg2 b476) b18 b148
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b330 : ¬ v 330 := u2x0 h.g19.c1710 (neg2 b62)
  have b282 : ¬ v 282 := u2x0 h.g15.c1338 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b6 : v 6 := u8x0 (d14960 v h) (neg2 b377) b4 b444 b544 (neg2 b85) b18 b60
  have b123 : ¬ v 123 := u8x0 (d15097 v h) (neg2 b6) b9 b81 b10 (neg2 b62) b252 (neg2 b69)
  have b58 : v 58 := u9x0 (d15098 v h) b123 b114 b124 (neg2 b36) (neg2 b20) (neg2 b62) b33 (neg2 b69)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b1 : v 1 := u8x0 (d14220 v h) (neg2 b58) b328 b280 b279 b327 (neg2 b62) (neg2 b84)
  have b7 : v 7 := u10x6 (d14595 v h) (neg2 b379) (neg2 b378) (neg2 b63) b9 b37 (neg2 b21) b59 b33 (neg2 b20)
  have b8 : ¬ v 8 := u4x3 h.g0.c3 (neg2 b1) (neg2 b7) (neg2 b3)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b219 : v 219 := u6x3 (d9860 v h) b80 (neg2 b72) b218 b8 b217
  have b158 : v 158 := u16x1 (d14243 v h) b34 b4 (neg2 b36) (neg2 b102) b149 (neg2 b85) b333 b285 b18 (neg2 b20) b330 b282 (neg2 b75) (neg2 b73) b148
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b95 : ¬ v 95 := u2x1 h.g9.c831 (neg2 b158)
  have b15 : ¬ v 15 := u4x1 h.g0.c7 (neg2 b1) (neg2 b3) (neg2 b16)
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  exact u6x6 (d9880 v h) b81 (neg2 b57) b248 b249 b9 b247

theorem d15100 (v : Nat → Prop) (h : Inputs v) : v 9 ∨ ¬ v 508 ∨ ¬ v 21 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : ¬ v 9 := fun z => rejected (Or.inl z)
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b444 : ¬ v 444 := u6x0 (d15094 v h) (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b25 : v 25 := u6x0 (d15065 v h) (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b27 : ¬ v 27 := u9x0 (d15096 v h) (neg2 b508) (neg2 b21) b444 (neg2 b25) (neg2 b20) (neg2 b476) b18 (neg2 b69)
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b98 : ¬ v 98 := u5x0 (d14967 v h) b208 (neg2 b21) (neg2 b20) (neg2 b69)
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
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
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b4 : v 4 := u9x0 (d15099 v h) b9 (neg2 b508) (neg2 b21) (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b58 : ¬ v 58 := u8x1 (d14220 v h) b1 b328 b280 b279 b327 (neg2 b62) (neg2 b84)
  have b7 : v 7 := u13x0 (d15048 v h) b208 (neg2 b36) b10 b58 (neg2 b4) b81 b124 (neg2 b20) (neg2 b476) b33 b138 (neg2 b69)
  have b123 : v 123 := u9x1 (d15098 v h) b58 b114 b124 (neg2 b36) (neg2 b20) (neg2 b62) b33 (neg2 b69)
  have b78 : v 78 := u13x0 (d15050 v h) (neg2 b7) (neg2 b36) b149 b58 (neg2 b4) (neg2 b102) (neg2 b20) (neg2 b62) b33 (neg2 b2) b18 (neg2 b173)
  have b6 : ¬ v 6 := u8x1 (d15097 v h) (neg2 b123) b9 b81 b10 (neg2 b62) b252 (neg2 b69)
  have b19 : ¬ v 19 := u8x7 (d9527 v h) (neg2 b78) b6 (neg2 b21) b10 b60 b444 b18
  exact u10x10 (d6357 v h) (neg2 b78) b444 b292 b340 (neg2 b93) (neg2 b85) b336 b288 b6 b19

theorem d15101 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 21 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b444 : ¬ v 444 := u6x0 (d15094 v h) (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b98 : ¬ v 98 := u5x0 (d14967 v h) b208 (neg2 b21) (neg2 b20) (neg2 b69)
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b25 : v 25 := u6x0 (d15065 v h) (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b25) (neg2 b29)
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b544 : ¬ v 544 := u7x0 (d14994 v h) b149 (neg2 b29) (neg2 b21) (neg2 b476) b18 b148
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b27 : ¬ v 27 := u9x0 (d15096 v h) (neg2 b508) (neg2 b21) b444 (neg2 b25) (neg2 b20) (neg2 b476) b18 (neg2 b69)
  have b61 : ¬ v 61 := u3x1 h.g27.c2429 (neg2 b476) b27
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b9 : v 9 := u8x0 (d15100 v h) (neg2 b508) (neg2 b21) (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b1 : ¬ v 1 := u4x0 h.g0.c60 (neg2 b9) (neg2 b25) (neg2 b29)
  have b58 : ¬ v 58 := u8x1 (d14220 v h) b1 b328 b280 b279 b327 (neg2 b62) (neg2 b84)
  have b4 : ¬ v 4 := u13x5 (d15048 v h) b7 b208 (neg2 b36) b10 b58 b81 b124 (neg2 b20) (neg2 b476) b33 b138 (neg2 b69)
  have b123 : v 123 := u9x1 (d15098 v h) b58 b114 b124 (neg2 b36) (neg2 b20) (neg2 b62) b33 (neg2 b69)
  have b6 : v 6 := u8x0 (d14960 v h) (neg2 b377) b4 b444 b544 (neg2 b85) b18 b60
  have b91 : v 91 := u2x1 h.g8.c692 (neg2 b123)
  have b5 : v 5 := u3x2 h.g10.c906 (neg2 b173) (neg2 b91)
  have b8 : ¬ v 8 := u6x2 (d6855 v h) b10 b27 (neg2 b5) (neg2 b3) (neg2 b2)
  exact u11x11 (d13868 v h) b7 b80 (neg2 b62) (neg2 b21) b33 b8 b18 (neg2 b20) (neg2 b5) (neg2 b6) (neg2 b69)

theorem d15102 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 9 ∨ v 4 ∨ v 81 ∨ ¬ v 21 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b508 : ¬ v 508 := u7x0 (d15101 v h) (neg2 b21) (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b444 : ¬ v 444 := u6x0 (d15094 v h) (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b25 : v 25 := u6x0 (d15065 v h) (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b25) (neg2 b29)
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b544 : ¬ v 544 := u7x0 (d14994 v h) b149 (neg2 b29) (neg2 b21) (neg2 b476) b18 b148
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b377 : ¬ v 377 := u8x1 (d14960 v h) b6 b4 b444 b544 (neg2 b85) b18 b60
  have b411 : v 411 := u8x1 (d14573 v h) b4 b18 b544 b444 (neg2 b85) b6 b60
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b78 : ¬ v 78 := u2x1 h.g26.c2277 b377
  have b373 : ¬ v 373 := u4x2 h.g40.c3559 (neg2 b69) (neg2 b137) (neg2 b411)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b26 : v 26 := u10x3 (d13384 v h) b99 b78 b18 (neg2 b21) b148 (neg2 b29) b153 (neg2 b74) (neg2 b73)
  have b35 : ¬ v 35 := u14x5 (d14611 v h) b99 b78 (neg2 b75) (neg2 b74) (neg2 b73) (neg2 b29) (neg2 b36) (neg2 b27) (neg2 b21) b18 (neg2 b20) b92 b148
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  have b1 : ¬ v 1 := u4x0 h.g0.c57 (neg2 b2) (neg2 b25) (neg2 b26)
  have b292 : ¬ v 292 := u4x1 (d11424 v h) b35 (neg2 b173) b81
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  exact u17x17 (d14578 v h) b19 b340 b292 b1 b508 b9 b149 (neg2 b36) b18 b159 b373 (neg2 b62) b444 b33 (neg2 b20) b6 (neg2 b69)

theorem d15103 (v : Nat → Prop) (h : Inputs v) : v 9 ∨ v 4 ∨ v 81 ∨ ¬ v 21 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : ¬ v 9 := fun z => rejected (Or.inl z)
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b508 : ¬ v 508 := u7x0 (d15101 v h) (neg2 b21) (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b444 : ¬ v 444 := u6x0 (d15094 v h) (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b98 : ¬ v 98 := u5x0 (d14967 v h) b208 (neg2 b21) (neg2 b20) (neg2 b69)
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b25 : v 25 := u6x0 (d15065 v h) (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b25) (neg2 b29)
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b544 : ¬ v 544 := u7x0 (d14994 v h) b149 (neg2 b29) (neg2 b21) (neg2 b476) b18 b148
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b6 : v 6 := u10x0 (d15102 v h) b9 b4 b81 (neg2 b21) (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b123 : ¬ v 123 := u8x0 (d15097 v h) (neg2 b6) b9 b81 b10 (neg2 b62) b252 (neg2 b69)
  have b58 : v 58 := u9x0 (d15098 v h) b123 b114 b124 (neg2 b36) (neg2 b20) (neg2 b62) b33 (neg2 b69)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  exact u10x10 (d14993 v h) b544 b508 (neg2 b379) b9 b4 b10 b373 b507 (neg2 b137) (neg2 b69)

theorem d15104 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 81 ∨ ¬ v 21 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b444 : ¬ v 444 := u6x0 (d15094 v h) (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b98 : ¬ v 98 := u5x0 (d14967 v h) b208 (neg2 b21) (neg2 b20) (neg2 b69)
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b25 : v 25 := u6x0 (d15065 v h) (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b25) (neg2 b29)
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b330 : ¬ v 330 := u2x0 h.g19.c1710 (neg2 b62)
  have b282 : ¬ v 282 := u2x0 h.g15.c1338 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b9 : v 9 := u9x0 (d15103 v h) b4 b81 (neg2 b21) (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b1 : ¬ v 1 := u4x0 h.g0.c60 (neg2 b9) (neg2 b25) (neg2 b29)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b58 : ¬ v 58 := u8x1 (d14220 v h) b1 b328 b280 b279 b327 (neg2 b62) (neg2 b84)
  have b78 : ¬ v 78 := u9x1 (d14246 v h) (neg2 b101) b26 b4 (neg2 b85) b333 b285 b330 b282
  have b123 : v 123 := u9x1 (d15098 v h) b58 b114 b124 (neg2 b36) (neg2 b20) (neg2 b62) b33 (neg2 b69)
  have b153 : v 153 := u10x7 (d13384 v h) b99 b78 b18 b26 (neg2 b21) b148 (neg2 b29) (neg2 b74) (neg2 b73)
  have b91 : v 91 := u2x1 h.g8.c692 (neg2 b123)
  have b92 : v 92 := u2x1 h.g9.c816 (neg2 b153)
  have b5 : v 5 := u3x2 h.g10.c906 (neg2 b173) (neg2 b91)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b8 : ¬ v 8 := u6x2 (d6855 v h) b10 b27 (neg2 b5) (neg2 b3) (neg2 b2)
  exact u11x11 (d13868 v h) b7 b80 (neg2 b62) (neg2 b21) b33 b8 b18 (neg2 b20) (neg2 b5) (neg2 b6) (neg2 b69)

theorem d15105 (v : Nat → Prop) (h : Inputs v) : v 81 ∨ ¬ v 21 ∨ ¬ v 20 ∨ ¬ v 476 ∨ v 33 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : ¬ v 81 := fun z => rejected (Or.inl z)
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b508 : ¬ v 508 := u7x0 (d15101 v h) (neg2 b21) (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b444 : ¬ v 444 := u6x0 (d15094 v h) (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b98 : ¬ v 98 := u5x0 (d14967 v h) b208 (neg2 b21) (neg2 b20) (neg2 b69)
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b25 : v 25 := u6x0 (d15065 v h) (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b25) (neg2 b29)
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b304 : ¬ v 304 := u7x0 (d12715 v h) b207 (neg2 b36) b208 (neg2 b102) b242 (neg2 b69)
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b352 : ¬ v 352 := u3x0 (d13653 v h) b208 (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b4 : v 4 := u8x0 (d15104 v h) b81 (neg2 b21) (neg2 b20) (neg2 b476) b33 b18 (neg2 b69)
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b58 : ¬ v 58 := u8x1 (d14220 v h) b1 b328 b280 b279 b327 (neg2 b62) (neg2 b84)
  have b7 : v 7 := u13x0 (d15048 v h) b208 (neg2 b36) b10 b58 (neg2 b4) b81 b124 (neg2 b20) (neg2 b476) b33 b138 (neg2 b69)
  have b123 : v 123 := u9x1 (d15098 v h) b58 b114 b124 (neg2 b36) (neg2 b20) (neg2 b62) b33 (neg2 b69)
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  have b78 : v 78 := u13x0 (d15050 v h) (neg2 b7) (neg2 b36) b149 b58 (neg2 b4) (neg2 b102) (neg2 b20) (neg2 b62) b33 (neg2 b2) b18 (neg2 b173)
  have b91 : v 91 := u2x1 h.g8.c692 (neg2 b123)
  have b349 : ¬ v 349 := u3x0 h.g21.c1859 (neg2 b78) b10
  have b301 : ¬ v 301 := u3x0 h.g17.c1487 (neg2 b78) b10
  have b351 : ¬ v 351 := u3x0 h.g21.c1872 (neg2 b91) b9
  have b303 : ¬ v 303 := u3x0 h.g17.c1500 (neg2 b91) b9
  exact u11x11 (d14848 v h) b10 b304 b508 b352 b351 b303 b301 b349 (neg2 b62) b507 (neg2 b85)

end Cached8101.AsymSevenEight
