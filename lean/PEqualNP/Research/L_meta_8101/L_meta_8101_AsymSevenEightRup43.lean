import PEqualNP.Research.L_meta_8101.L_meta_8101_AsymSevenEightRup42

namespace Cached8101.AsymSevenEight

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d18402 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ v 25 ∨ ¬ v 3 ∨ v 508 ∨ ¬ v 20 ∨ ¬ v 102 ∨ ¬ v 101 ∨ v 373 ∨ ¬ v 68 ∨ ¬ v 378 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b2 : ¬ v 2 := u4x0 h.g0.c38 (neg2 b9) (neg2 b18) (neg2 b21)
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b323 : v 323 := u6x0 (d16256 v h) (neg2 b20) (neg2 b21) (neg2 b68) (neg2 b376) (neg2 b18)
  have b60 : ¬ v 60 := u3x1 h.g27.c2428 (neg2 b476) b26
  have b608 : ¬ v 608 := u3x0 h.g38.c3399 (neg2 b62) b28
  have b610 : ¬ v 610 := u3x0 h.g38.c3412 (neg2 b323) b25
  have b8 : ¬ v 8 := u12x0 (d18358 v h) b60 (neg2 b323) b2 (neg2 b3) (neg2 b20) (neg2 b102) (neg2 b379) b373 b444 (neg2 b6) b10
  have b281 : ¬ v 281 := u6x0 (d10269 v h) b26 b610 b608 (neg2 b101) b607
  have b375 : v 375 := u6x1 (d4432 v h) (neg2 b58) b608 b25 b610 (neg2 b101)
  have b425 : ¬ v 425 := u2x0 h.g25.c2224 b281
  have b426 : ¬ v 426 := u7x1 (d16273 v h) (neg2 b375) (neg2 b21) (neg2 b20) b508 (neg2 b68) (neg2 b18)
  exact u5x5 (d9909 v h) (neg2 b62) (neg2 b378) b8 b426 b425

theorem d18403 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ v 21 ∨ ¬ v 3 ∨ v 508 ∨ v 19 ∨ ¬ v 27 ∨ ¬ v 20 ∨ v 154 ∨ v 243 ∨ v 79 ∨ ¬ v 58 ∨ ¬ v 378 ∨ v 5 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b85 : v 85 := u16x0 (d18390 v h) b78 b508 b19 (neg2 b27) b34 b154 b243 b79 (neg2 b58) b443 b5 (neg2 b29) b444 (neg2 b18) (neg2 b9)
  exact u18x18 (d18401 v h) b21 (neg2 b85) b78 (neg2 b3) b508 b19 (neg2 b27) (neg2 b20) b243 b79 (neg2 b58) (neg2 b378) b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)

theorem d18404 (v : Nat → Prop) (h : Inputs v) : ¬ v 193 ∨ v 21 ∨ v 508 ∨ v 19 ∨ ¬ v 27 ∨ v 243 ∨ v 79 ∨ v 289 ∨ v 337 ∨ v 507 ∨ v 575 ∨ v 443 ∨ v 5 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b193 : v 193 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b93 : v 93 := u2x1 h.g11.c968 (neg2 b193)
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  exact u19x19 (d18389 v h) b21 (neg2 b93) (neg2 b39) b291 b339 b508 b19 (neg2 b27) b243 b79 b289 b337 b507 b575 b443 b5 (neg2 b29) b444 (neg2 b9)

theorem d18405 (v : Nat → Prop) (h : Inputs v) : v 208 ∨ v 79 ∨ v 5 ∨ ¬ v 29 ∨ v 444 ∨ v 69 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : ¬ v 208 := fun z => rejected (Or.inl z)
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b70 : ¬ v 70 := u2x0 (d18220 v h) b5
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b20 : v 20 := u10x0 (d18320 v h) b208 b79 b5 (neg2 b29) b444 b69 (neg2 b18) (neg2 b6) (neg2 b9)
  have b27 : v 27 := u13x0 (d18361 v h) (neg2 b20) b208 b79 (neg2 b68) b59 (neg2 b378) b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b19 : ¬ v 19 := u13x0 (d18375 v h) (neg2 b20) b208 b79 (neg2 b68) b59 (neg2 b378) b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b508 : ¬ v 508 := u16x0 (d18388 v h) b19 (neg2 b27) (neg2 b20) (neg2 b102) (neg2 b101) b79 (neg2 b68) b59 (neg2 b378) b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b3 : v 3 := u17x0 (d18400 v h) b508 b19 (neg2 b27) (neg2 b20) b154 b243 b79 (neg2 b68) b59 (neg2 b378) b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b21 : ¬ v 21 := u15x0 (d18402 v h) b25 (neg2 b3) b508 (neg2 b20) (neg2 b102) (neg2 b101) b373 (neg2 b68) (neg2 b378) (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b33 : v 33 := u7x0 (d17801 v h) b5 b508 b444 b21 (neg2 b58) b443
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b17 : ¬ v 17 := u4x0 h.g4.c339 (neg2 b20) (neg2 b33) (neg2 b36)
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b193 : ¬ v 193 := u16x0 (d18404 v h) b21 b508 b19 (neg2 b27) b243 b79 b289 b337 b507 b575 b443 b5 (neg2 b29) b444 (neg2 b9)
  have b93 : ¬ v 93 := u10x3 (d18257 v h) b35 b193 b19 (neg2 b102) b79 b289 b337 b443 b444
  have b192 : v 192 := u6x5 (d9844 v h) b79 (neg2 b75) b193 b194 b35
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b86 : v 86 := u2x1 h.g11.c965 (neg2 b192)
  have b38 : v 38 := u2x1 h.g11.c967 (neg2 b192)
  have b177 : v 177 := u6x3 (d9832 v h) b79 (neg2 b57) b179 b5 b178
  have b11 : v 11 := u2x1 h.g10.c925 (neg2 b177)
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b64 : ¬ v 64 := u3x1 h.g28.c2431 (neg2 b476) b30
  have b7 : ¬ v 7 := u4x0 h.g1.c104 (neg2 b11) (neg2 b36) (neg2 b38)
  have b548 : ¬ v 548 := u2x0 h.g32.c2759 b64
  exact u8x8 (d18397 v h) b548 b7 (neg2 b86) b17 b19 (neg2 b58) (neg2 b378) b444

theorem d18406 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 137 ∨ ¬ v 19 ∨ ¬ v 172 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b43 : v 43 := u3x2 h.g10.c903 (neg2 b172) (neg2 b89)
  have b42 : v 42 := u3x2 h.g8.c765 (neg2 b137) (neg2 b89)
  exact u4x4 h.g4.c372 (neg2 b18) (neg2 b19) (neg2 b42) (neg2 b43)

theorem d18407 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ v 89 ∨ ¬ v 16 ∨ ¬ v 85 ∨ v 3 ∨ v 544 ∨ ¬ v 100 ∨ v 291 ∨ v 27 ∨ ¬ v 19 ∨ v 604 ∨ v 188 ∨ v 79 ∨ v 289 ∨ ¬ v 58 ∨ v 443 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inl z))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b604 : ¬ v 604 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b188 : ¬ v 188 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b24 : ¬ v 24 := u4x3 h.g2.c186 (neg2 b6) (neg2 b16) (neg2 b19)
  have b61 : ¬ v 61 := u3x1 h.g27.c2429 (neg2 b476) b27
  have b382 : v 382 := u2x0 h.g37.c3248 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b187 : v 187 := u6x4 (d9841 v h) b79 (neg2 b74) b189 b188 b27
  have b287 : ¬ v 287 := u6x5 (d10021 v h) b89 b292 b291 b289 b288
  have b30 : v 30 := u2x1 h.g11.c953 (neg2 b187)
  have b12 : v 12 := u12x2 (d18132 v h) b544 b3 (neg2 b30) b24 (neg2 b100) b604 (neg2 b85) b444 (neg2 b18) (neg2 b58) b443
  have b22 : ¬ v 22 := u4x3 h.g2.c184 (neg2 b6) (neg2 b12) (neg2 b19)
  exact u8x8 (d14160 v h) b287 (neg2 b380) (neg2 b382) (neg2 b12) (neg2 b16) b22 b61 b24

theorem d18408 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 102 ∨ ¬ v 508 ∨ ¬ v 100 ∨ v 27 ∨ ¬ v 19 ∨ v 20 ∨ ¬ v 208 ∨ v 79 ∨ v 289 ∨ v 337 ∨ ¬ v 68 ∨ ¬ v 378 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b173 : ¬ v 173 := u5x4 (d7213 v h) (neg2 b476) b443 (neg2 b208) b444
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b224 : ¬ v 224 := u2x0 h.g12.c1096 (neg2 b100)
  have b223 : v 223 := u6x3 (d9864 v h) b80 (neg2 b73) b224 b20 b222
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  have b14 : ¬ v 14 := u4x1 h.g2.c185 (neg2 b6) (neg2 b19) (neg2 b23)
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b339 : ¬ v 339 := u3x0 h.g20.c1785 (neg2 b94) b27
  have b291 : ¬ v 291 := u3x0 h.g16.c1413 (neg2 b94) b27
  have b604 : ¬ v 604 := u3x0 h.g38.c3358 (neg2 b62) b20
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b188 : ¬ v 188 := u2x0 h.g11.c955 (neg2 b94)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b137 : v 137 := u4x1 (d10378 v h) (neg2 b62) b136 b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b89 : ¬ v 89 := u5x0 (d18406 v h) (neg2 b137) (neg2 b19) (neg2 b172) (neg2 b18)
  have b101 : ¬ v 101 := u19x0 (d18407 v h) b89 (neg2 b16) (neg2 b85) b3 b544 (neg2 b100) b291 b27 (neg2 b19) b604 b188 b79 b289 (neg2 b58) b443 b444 (neg2 b18) (neg2 b6)
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b8 : v 8 := u6x0 (d17957 v h) b136 b218 b219 (neg2 b208) (neg2 b68)
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b287 : ¬ v 287 := u6x5 (d10021 v h) b89 b292 b291 b289 b288
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b457 : ¬ v 457 := u2x0 h.g26.c2350 b287
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b458 : v 458 := u5x4 (d9933 v h) (neg2 b62) (neg2 b378) b20 b457
  have b90 : v 90 := u6x0 (d10077 v h) b340 b337 (neg2 b335) b339 b336
  have b52 : v 52 := u2x1 h.g27.c2355 (neg2 b458)
  have b51 : v 51 := u3x2 h.g10.c904 (neg2 b172) (neg2 b90)
  exact u4x4 h.g3.c294 (neg2 b6) (neg2 b8) (neg2 b51) (neg2 b52)

theorem d18409 (v : Nat → Prop) (h : Inputs v) : v 287 ∨ v 340 ∨ v 17 ∨ ¬ v 3 ∨ v 339 ∨ v 61 ∨ ¬ v 172 ∨ v 337 ∨ v 443 ∨ v 444 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b287 : ¬ v 287 := fun z => rejected (Or.inl z)
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b449 : ¬ v 449 := u2x0 h.g26.c2328 b287
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b450 : v 450 := u4x2 (d9742 v h) b61 b449 b17
  have b90 : v 90 := u6x0 (d10077 v h) b340 b337 (neg2 b335) b339 b336
  have b49 : v 49 := u2x1 h.g26.c2333 (neg2 b450)
  have b51 : v 51 := u3x2 h.g10.c904 (neg2 b172) (neg2 b90)
  exact u4x4 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b49) (neg2 b51)

theorem d18410 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ v 17 ∨ ¬ v 3 ∨ v 339 ∨ v 291 ∨ v 27 ∨ v 178 ∨ ¬ v 172 ∨ v 188 ∨ v 79 ∨ v 289 ∨ v 337 ∨ v 607 ∨ v 443 ∨ v 5 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b178 : ¬ v 178 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b188 : ¬ v 188 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b607 : ¬ v 607 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b61 : ¬ v 61 := u3x1 h.g27.c2429 (neg2 b476) b27
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b187 : v 187 := u6x4 (d9841 v h) b79 (neg2 b74) b189 b188 b27
  have b30 : v 30 := u2x1 h.g11.c953 (neg2 b187)
  have b11 : ¬ v 11 := u4x1 h.g0.c79 (neg2 b9) (neg2 b29) (neg2 b30)
  have b177 : ¬ v 177 := u2x0 h.g10.c925 b11
  have b179 : v 179 := u6x2 (d9832 v h) b79 (neg2 b57) b177 b5 b178
  have b15 : v 15 := u2x1 h.g10.c931 (neg2 b179)
  have b32 : ¬ v 32 := u4x3 h.g0.c81 (neg2 b9) (neg2 b15) (neg2 b29)
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b608 : ¬ v 608 := u2x0 h.g38.c3394 b66
  have b287 : v 287 := u11x0 (d18409 v h) b340 b17 (neg2 b3) b339 b61 (neg2 b172) b337 b443 b444 (neg2 b6)
  have b89 : v 89 := u6x0 (d10021 v h) b292 b291 b289 b288 (neg2 b287)
  have b610 : v 610 := u6x2 (d10268 v h) b27 (neg2 b287) b608 (neg2 b101) b607
  have b43 : v 43 := u3x2 h.g10.c903 (neg2 b172) (neg2 b89)
  have b335 : ¬ v 335 := u3x1 h.g38.c3414 (neg2 b610) b27
  have b41 : ¬ v 41 := u4x2 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b43)
  have b450 : ¬ v 450 := u2x0 h.g26.c2331 b335
  have b449 : ¬ v 449 := u2x0 h.g26.c2330 b41
  exact u4x4 (d9742 v h) b61 b449 b450 b17

theorem d18411 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ ¬ v 508 ∨ v 27 ∨ ¬ v 19 ∨ v 20 ∨ ¬ v 208 ∨ v 79 ∨ ¬ v 68 ∨ v 59 ∨ ¬ v 378 ∨ v 5 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b612 : ¬ v 612 := u3x0 (d13544 v h) (neg2 b508) (neg2 b476)
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b173 : ¬ v 173 := u5x4 (d7213 v h) (neg2 b476) b443 (neg2 b208) b444
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b100 : v 100 := u8x2 (d17778 v h) b93 b79 b27 b5 (neg2 b29) (neg2 b58) (neg2 b9)
  have b224 : ¬ v 224 := u2x0 h.g12.c1096 (neg2 b100)
  have b223 : v 223 := u6x3 (d9864 v h) b80 (neg2 b73) b224 b20 b222
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  have b14 : ¬ v 14 := u4x1 h.g2.c185 (neg2 b6) (neg2 b19) (neg2 b23)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b339 : ¬ v 339 := u3x0 h.g20.c1785 (neg2 b94) b27
  have b291 : ¬ v 291 := u3x0 h.g16.c1413 (neg2 b94) b27
  have b61 : ¬ v 61 := u3x1 h.g27.c2429 (neg2 b476) b27
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b188 : ¬ v 188 := u2x0 h.g11.c955 (neg2 b94)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b3 : v 3 := u17x0 (d18408 v h) (neg2 b102) (neg2 b508) (neg2 b100) b27 (neg2 b19) b20 (neg2 b208) b79 b289 b337 (neg2 b68) (neg2 b378) b444 (neg2 b18) (neg2 b6) b10
  have b17 : ¬ v 17 := u4x2 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b19)
  have b101 : ¬ v 101 := u19x0 (d18410 v h) b17 (neg2 b3) b339 b291 b27 b178 (neg2 b172) b188 b79 b289 b337 b607 b443 b5 (neg2 b29) b444 (neg2 b6) (neg2 b9)
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b8 : v 8 := u6x4 (d9860 v h) b80 (neg2 b72) b218 b219 b217
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b287 : v 287 := u11x0 (d18409 v h) b340 b17 (neg2 b3) b339 b61 (neg2 b172) b337 b443 b444 (neg2 b6)
  have b389 : ¬ v 389 := u2x0 h.g23.c2088 (neg2 b287)
  have b614 : v 614 := u5x2 (d10273 v h) b35 (neg2 b287) b612 (neg2 b102)
  have b390 : v 390 := u5x2 (d9716 v h) b59 (neg2 b377) b5 b389
  have b323 : ¬ v 323 := u3x1 h.g39.c3453 (neg2 b614) b33
  exact u2x2 h.g23.c2090 (neg2 b390) b323

theorem d18412 (v : Nat → Prop) (h : Inputs v) : ¬ v 252 ∨ v 218 ∨ v 339 ∨ v 291 ∨ v 27 ∨ ¬ v 19 ∨ v 178 ∨ ¬ v 172 ∨ v 138 ∨ v 188 ∨ v 79 ∨ v 443 ∨ ¬ v 68 ∨ v 5 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b252 : v 252 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inl z))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b178 : ¬ v 178 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b188 : ¬ v 188 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b85 : ¬ v 85 := u2x1 h.g14.c1214 (neg2 b252)
  have b88 : v 88 := u2x1 h.g14.c1213 (neg2 b252)
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b35 : v 35 := u3x2 h.g10.c902 (neg2 b172) (neg2 b88)
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  have b8 : ¬ v 8 := u4x1 h.g2.c238 (neg2 b6) (neg2 b35) (neg2 b36)
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b219 : v 219 := u6x3 (d9860 v h) b80 (neg2 b72) b218 b8 b217
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b101 : v 101 := u2x1 h.g12.c1081 (neg2 b219)
  have b17 : ¬ v 17 := u4x2 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b19)
  exact u19x19 (d18410 v h) (neg2 b101) b17 (neg2 b3) b339 b291 b27 b178 (neg2 b172) b188 b79 b289 b337 b607 b443 b5 (neg2 b29) b444 (neg2 b6) (neg2 b9)

theorem d18413 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 27 ∨ ¬ v 19 ∨ v 20 ∨ ¬ v 208 ∨ v 79 ∨ ¬ v 68 ∨ v 59 ∨ ¬ v 378 ∨ v 5 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b188 : ¬ v 188 := u2x0 h.g11.c955 (neg2 b94)
  have b173 : ¬ v 173 := u5x4 (d7213 v h) (neg2 b476) b443 (neg2 b208) b444
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b291 : ¬ v 291 := u3x0 h.g16.c1413 (neg2 b94) b27
  have b339 : ¬ v 339 := u3x0 h.g20.c1785 (neg2 b94) b27
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b100 : v 100 := u8x2 (d17778 v h) b93 b79 b27 b5 (neg2 b29) (neg2 b58) (neg2 b9)
  have b224 : ¬ v 224 := u2x0 h.g12.c1096 (neg2 b100)
  have b223 : v 223 := u6x3 (d9864 v h) b80 (neg2 b73) b224 b20 b222
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  have b14 : ¬ v 14 := u4x1 h.g2.c185 (neg2 b6) (neg2 b19) (neg2 b23)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b252 : ¬ v 252 := u18x0 (d18412 v h) b218 b339 b291 b27 (neg2 b19) b178 (neg2 b172) b138 b188 b79 b443 (neg2 b68) b5 (neg2 b29) b444 (neg2 b6) (neg2 b9)
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b102 : ¬ v 102 := u16x0 (d18411 v h) (neg2 b508) b27 (neg2 b19) b20 (neg2 b208) b79 (neg2 b68) b59 (neg2 b378) b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  exact u2x2 h.g14.c1219 (neg2 b254) b102

theorem d18414 (v : Nat → Prop) (h : Inputs v) : ¬ v 137 ∨ v 292 ∨ v 340 ∨ v 339 ∨ v 291 ∨ ¬ v 19 ∨ ¬ v 172 ∨ v 289 ∨ v 337 ∨ v 443 ∨ v 444 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inl z))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b89 : ¬ v 89 := u5x0 (d18406 v h) (neg2 b137) (neg2 b19) (neg2 b172) (neg2 b18)
  have b287 : ¬ v 287 := u6x5 (d10021 v h) b89 b292 b291 b289 b288
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b90 : v 90 := u6x0 (d10077 v h) b340 b337 (neg2 b335) b339 b336
  have b50 : v 50 := u3x2 h.g8.c766 (neg2 b137) (neg2 b90)
  have b51 : v 51 := u3x2 h.g10.c904 (neg2 b172) (neg2 b90)
  exact u4x4 h.g4.c400 (neg2 b18) (neg2 b19) (neg2 b50) (neg2 b51)

theorem d18415 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ v 339 ∨ v 291 ∨ v 27 ∨ ¬ v 19 ∨ v 178 ∨ ¬ v 172 ∨ v 138 ∨ v 188 ∨ v 79 ∨ v 443 ∨ ¬ v 68 ∨ v 5 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inl z))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b178 : ¬ v 178 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b188 : ¬ v 188 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b137 : ¬ v 137 := u12x0 (d18414 v h) b292 b340 b339 b291 (neg2 b19) (neg2 b172) b289 b337 b443 b444 (neg2 b18)
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b17 : ¬ v 17 := u4x2 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b19)
  exact u19x19 (d18410 v h) (neg2 b101) b17 (neg2 b3) b339 b291 b27 b178 (neg2 b172) b188 b79 b289 b337 b607 b443 b5 (neg2 b29) b444 (neg2 b6) (neg2 b9)

theorem d18416 (v : Nat → Prop) (h : Inputs v) : v 137 ∨ ¬ v 8 ∨ v 508 ∨ v 138 ∨ v 443 ∨ ¬ v 68 ∨ v 5 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b137 : ¬ v 137 := fun z => rejected (Or.inl z)
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  have b2 : v 2 := u4x0 (d15548 v h) b137 (neg2 b58) b138
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b33 : v 33 := u7x0 (d17801 v h) b5 b508 b444 b21 (neg2 b58) b443
  exact u4x4 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b33) (neg2 b36)

theorem d18417 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ ¬ v 137 ∨ v 35 ∨ v 339 ∨ v 291 ∨ ¬ v 19 ∨ ¬ v 172 ∨ v 289 ∨ v 337 ∨ v 443 ∨ v 444 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  exact u12x12 (d18414 v h) (neg2 b137) b292 b340 b339 b291 (neg2 b19) (neg2 b172) b289 b337 b443 b444 (neg2 b18)

theorem d18418 (v : Nat → Prop) (h : Inputs v) : ¬ v 335 ∨ v 39 ∨ v 584 ∨ ¬ v 95 ∨ v 35 ∨ v 508 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b335 : v 335 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inl z))
  have b584 : ¬ v 584 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b509 : v 509 := u5x2 (d10121 v h) b35 (neg2 b335) b508 b507
  have b586 : ¬ v 586 := u3x0 h.g36.c3158 (neg2 b335) b35
  have b311 : ¬ v 311 := u3x1 h.g29.c2566 (neg2 b509) b39
  exact u5x5 (d10215 v h) b311 b586 (neg2 b95) b584 b583

theorem d18419 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ v 584 ∨ ¬ v 95 ∨ v 35 ∨ v 508 ∨ ¬ v 58 ∨ v 443 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b584 : ¬ v 584 := fun z => rejected (Or.inr (Or.inl z))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b335 : ¬ v 335 := u7x0 (d18418 v h) b39 b584 (neg2 b95) b35 b508 (neg2 b58)
  have b445 : v 445 := u4x1 (d10342 v h) b335 b443 b444
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b509 : ¬ v 509 := u3x0 h.g29.c2563 (neg2 b287) b35
  have b586 : v 586 := u6x2 (d10217 v h) b35 (neg2 b287) (neg2 b95) b584 b583
  have b359 : ¬ v 359 := u5x1 (d10125 v h) b39 b509 b508 b507
  exact u2x2 h.g36.c3155 (neg2 b586) b359

theorem d18420 (v : Nat → Prop) (h : Inputs v) : ¬ v 287 ∨ ¬ v 39 ∨ v 584 ∨ ¬ v 95 ∨ v 35 ∨ v 508 ∨ ¬ v 58 ∨ v 5 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b584 : ¬ v 584 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b374 : ¬ v 374 := u3x0 h.g23.c2058 (neg2 b287) b5
  have b509 : ¬ v 509 := u3x0 h.g29.c2563 (neg2 b287) b35
  have b586 : v 586 := u6x2 (d10217 v h) b35 (neg2 b287) (neg2 b95) b584 b583
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b359 : v 359 := u2x1 h.g36.c3155 (neg2 b586)
  have b37 : v 37 := u3x2 h.g36.c3160 (neg2 b586) (neg2 b347)
  have b13 : v 13 := u3x2 h.g23.c2070 (neg2 b375) (neg2 b359)
  exact u4x4 h.g1.c108 (neg2 b9) (neg2 b13) (neg2 b37) (neg2 b39)

theorem d18421 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 19 ∨ v 20 ∨ ¬ v 208 ∨ v 79 ∨ ¬ v 68 ∨ v 59 ∨ ¬ v 378 ∨ v 5 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b173 : ¬ v 173 := u5x4 (d7213 v h) (neg2 b476) b443 (neg2 b208) b444
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b188 : ¬ v 188 := u2x0 h.g11.c955 (neg2 b94)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b61 : ¬ v 61 := u3x1 h.g27.c2429 (neg2 b476) b27
  have b291 : ¬ v 291 := u3x0 h.g16.c1413 (neg2 b94) b27
  have b339 : ¬ v 339 := u3x0 h.g20.c1785 (neg2 b94) b27
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b100 : v 100 := u8x2 (d17778 v h) b93 b79 b27 b5 (neg2 b29) (neg2 b58) (neg2 b9)
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b224 : ¬ v 224 := u2x0 h.g12.c1096 (neg2 b100)
  have b223 : v 223 := u6x3 (d9864 v h) b80 (neg2 b73) b224 b20 b222
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  have b14 : ¬ v 14 := u4x1 h.g2.c185 (neg2 b6) (neg2 b19) (neg2 b23)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b252 : ¬ v 252 := u18x0 (d18412 v h) b218 b339 b291 b27 (neg2 b19) b178 (neg2 b172) b138 b188 b79 b443 (neg2 b68) b5 (neg2 b29) b444 (neg2 b6) (neg2 b9)
  have b508 : ¬ v 508 := u15x0 (d18413 v h) b27 (neg2 b19) b20 (neg2 b208) b79 (neg2 b68) b59 (neg2 b378) b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b101 : ¬ v 101 := u18x0 (d18415 v h) b339 b291 b27 (neg2 b19) b178 (neg2 b172) b138 b188 b79 b443 (neg2 b68) b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b8 : v 8 := u6x4 (d9860 v h) b80 (neg2 b72) b218 b219 b217
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b137 : v 137 := u10x0 (d18416 v h) (neg2 b8) b508 b138 b443 (neg2 b68) b5 b444 (neg2 b18) (neg2 b9)
  have b102 : ¬ v 102 := u12x0 (d18417 v h) (neg2 b137) b35 b339 b291 (neg2 b19) (neg2 b172) b289 b337 b443 b444 (neg2 b18)
  have b254 : ¬ v 254 := u2x0 h.g14.c1219 b102
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b81 : v 81 := u6x0 (d9884 v h) (neg2 b72) b254 b10 b252 b253
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b584 : ¬ v 584 := u2x0 h.g36.c3139 (neg2 b81)
  have b33 : v 33 := u3x2 h.g7.c619 (neg2 b68) (neg2 b81)
  have b39 : v 39 := u8x0 (d18419 v h) b584 (neg2 b95) b35 b508 (neg2 b58) b443 b444
  have b17 : ¬ v 17 := u4x0 h.g4.c342 (neg2 b23) (neg2 b33) (neg2 b39)
  have b287 : ¬ v 287 := u9x0 (d18420 v h) (neg2 b39) b584 (neg2 b95) b35 b508 (neg2 b58) b5 (neg2 b9)
  have b449 : ¬ v 449 := u2x0 h.g26.c2328 b287
  have b457 : ¬ v 457 := u2x0 h.g26.c2350 b287
  have b450 : v 450 := u4x2 (d9742 v h) b61 b449 b17
  have b458 : v 458 := u5x4 (d9933 v h) (neg2 b62) (neg2 b378) b20 b457
  have b49 : v 49 := u2x1 h.g26.c2333 (neg2 b450)
  have b52 : v 52 := u2x1 h.g27.c2355 (neg2 b458)
  exact u4x4 h.g6.c535 (neg2 b33) (neg2 b36) (neg2 b49) (neg2 b52)

theorem d18422 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 154 ∨ v 544 ∨ v 26 ∨ ¬ v 27 ∨ v 153 ∨ ¬ v 68 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inl z))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b60 : ¬ v 60 := u3x1 h.g27.c2428 (neg2 b476) b26
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b152 : v 152 := u6x4 (d9817 v h) b78 (neg2 b74) b154 b153 b26
  have b85 : v 85 := u2x1 h.g9.c813 (neg2 b152)
  have b30 : v 30 := u2x1 h.g9.c815 (neg2 b152)
  have b12 : v 12 := u6x1 (d15775 v h) b544 (neg2 b85) b3 (neg2 b58) b60
  exact u4x4 h.g2.c212 (neg2 b6) (neg2 b12) (neg2 b27) (neg2 b30)

theorem d18423 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ v 35 ∨ v 154 ∨ ¬ v 102 ∨ v 21 ∨ v 26 ∨ ¬ v 19 ∨ v 178 ∨ ¬ v 172 ∨ v 138 ∨ v 153 ∨ v 79 ∨ v 289 ∨ v 337 ∨ v 443 ∨ v 5 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b178 : ¬ v 178 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b152 : v 152 := u6x4 (d9817 v h) b78 (neg2 b74) b154 b153 b26
  have b137 : v 137 := u4x1 (d10378 v h) (neg2 b62) b136 b138
  have b30 : v 30 := u2x1 h.g9.c815 (neg2 b152)
  have b11 : ¬ v 11 := u4x1 h.g0.c79 (neg2 b9) (neg2 b29) (neg2 b30)
  have b177 : ¬ v 177 := u2x0 h.g10.c925 b11
  have b179 : v 179 := u6x2 (d9832 v h) b79 (neg2 b57) b177 b5 b178
  have b100 : v 100 := u2x1 h.g10.c929 (neg2 b179)
  have b243 : v 243 := u5x2 (d10006 v h) (neg2 b100) b21 b242 b241
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b291 : ¬ v 291 := u3x0 h.g16.c1414 (neg2 b95) b35
  have b339 : ¬ v 339 := u3x0 h.g20.c1786 (neg2 b95) b35
  exact u12x12 (d18417 v h) (neg2 b102) (neg2 b137) b35 b339 b291 (neg2 b19) (neg2 b172) b289 b337 b443 b444 (neg2 b18)

theorem d18424 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ v 310 ∨ v 358 ∨ v 30 ∨ ¬ v 78 ∨ v 548 ∨ ¬ v 86 ∨ ¬ v 94 ∨ v 547 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : ¬ v 12 := fun z => rejected (Or.inl z)
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inl z))
  have b358 : ¬ v 358 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b354 : ¬ v 354 := u1x0 (d17300 v h) 
  have b306 : ¬ v 306 := u1x0 (d17290 v h) 
  have b355 : ¬ v 355 := u3x0 h.g21.c1904 (neg2 b78) b12
  have b307 : ¬ v 307 := u3x0 h.g17.c1532 (neg2 b78) b12
  have b353 : ¬ v 353 := u6x4 (d10099 v h) b30 (neg2 b94) b354 b355 b358
  have b305 : ¬ v 305 := u6x3 (d10043 v h) b30 (neg2 b94) b310 b307 b306
  have b550 : ¬ v 550 := u2x0 h.g32.c2776 b353
  exact u5x5 (d10143 v h) b305 (neg2 b86) b548 b547 b550

theorem d18425 (v : Nat → Prop) (h : Inputs v) : v 1 ∨ v 17 ∨ v 25 ∨ ¬ v 101 ∨ ¬ v 86 ∨ ¬ v 94 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : ¬ v 1 := fun z => rejected (Or.inl z)
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  exact u8x8 (d17688 v h) (neg2 b101) b25 (neg2 b94) (neg2 b86) b325 b277 b17 (neg2 b58)

theorem d18426 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 78 ∨ ¬ v 1 ∨ ¬ v 3 ∨ ¬ v 101 ∨ v 548 ∨ ¬ v 86 ∨ ¬ v 94 ∨ v 547 ∨ ¬ v 29 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b358 : ¬ v 358 := u3x0 h.g21.c1928 (neg2 b101) b30
  have b310 : ¬ v 310 := u3x0 h.g17.c1556 (neg2 b101) b30
  exact u9x9 (d18424 v h) b12 b310 b358 b30 (neg2 b78) b548 (neg2 b86) (neg2 b94) b547

theorem d18427 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 1 ∨ ¬ v 3 ∨ ¬ v 101 ∨ ¬ v 102 ∨ v 81 ∨ v 21 ∨ v 26 ∨ ¬ v 19 ∨ v 178 ∨ v 548 ∨ ¬ v 172 ∨ v 138 ∨ ¬ v 94 ∨ v 79 ∨ v 289 ∨ v 337 ∨ v 547 ∨ v 443 ∨ v 5 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b178 : ¬ v 178 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))))
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b153 : ¬ v 153 := u2x0 h.g9.c817 (neg2 b94)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b78 : v 78 := u20x0 (d18423 v h) b35 b154 (neg2 b102) b21 b26 (neg2 b19) b178 (neg2 b172) b138 b153 b79 b289 b337 b443 b5 (neg2 b29) b444 (neg2 b18) (neg2 b9)
  have b11 : ¬ v 11 := u11x0 (d18426 v h) (neg2 b78) (neg2 b1) (neg2 b3) (neg2 b101) b548 (neg2 b86) (neg2 b94) b547 (neg2 b29) (neg2 b9)
  have b177 : ¬ v 177 := u2x0 h.g10.c925 b11
  have b179 : v 179 := u6x2 (d9832 v h) b79 (neg2 b57) b177 b5 b178
  have b100 : v 100 := u2x1 h.g10.c929 (neg2 b179)
  have b15 : v 15 := u2x1 h.g10.c931 (neg2 b179)
  have b259 : ¬ v 259 := u2x0 h.g14.c1234 (neg2 b100)
  have b16 : ¬ v 16 := u4x3 h.g0.c7 (neg2 b1) (neg2 b15) (neg2 b3)
  have b254 : v 254 := u15x0 (d18374 v h) b259 b81 (neg2 b78) b21 b35 (neg2 b19) (neg2 b102) b79 b289 b337 b443 b444 (neg2 b6) b10
  exact u2x2 h.g14.c1221 (neg2 b254) b16

theorem d18428 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ ¬ v 102 ∨ ¬ v 508 ∨ ¬ v 27 ∨ ¬ v 19 ∨ v 20 ∨ ¬ v 208 ∨ v 79 ∨ v 443 ∨ ¬ v 68 ∨ v 5 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b282 : ¬ v 282 := u1x0 (d17285 v h) 
  have b330 : ¬ v 330 := u1x0 (d17295 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b21 : ¬ v 21 := u4x1 h.g3.c323 (neg2 b19) (neg2 b27) (neg2 b29)
  have b26 : ¬ v 26 := u4x2 h.g3.c316 (neg2 b18) (neg2 b19) (neg2 b27)
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b548 : ¬ v 548 := u3x0 h.g32.c2764 (neg2 b62) b20
  have b173 : ¬ v 173 := u5x4 (d7213 v h) (neg2 b476) b443 (neg2 b208) b444
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b153 : ¬ v 153 := u2x0 h.g9.c817 (neg2 b94)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b286 : ¬ v 286 := u3x0 h.g15.c1375 (neg2 b101) b26
  have b334 : ¬ v 334 := u3x0 h.g19.c1747 (neg2 b101) b26
  have b3 : v 3 := u8x0 (d18422 v h) b154 b544 b26 (neg2 b27) b153 (neg2 b68) (neg2 b6)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b17 : ¬ v 17 := u4x2 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b19)
  have b1 : v 1 := u7x0 (d18425 v h) b17 b25 (neg2 b101) (neg2 b86) (neg2 b94) (neg2 b58)
  have b35 : v 35 := u25x0 (d18427 v h) (neg2 b1) (neg2 b3) (neg2 b101) (neg2 b102) b81 b21 b26 (neg2 b19) b178 b548 (neg2 b172) b138 (neg2 b94) b79 b289 b337 b547 b443 b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b8 : ¬ v 8 := u4x1 h.g2.c238 (neg2 b6) (neg2 b35) (neg2 b36)
  have b34 : ¬ v 34 := u4x2 h.g4.c344 (neg2 b18) (neg2 b19) (neg2 b35)
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b78 : v 78 := u9x0 (d14553 v h) (neg2 b35) b26 b34 b154 b159 (neg2 b27) (neg2 b62) b92
  have b87 : ¬ v 87 := u9x0 (d5824 v h) (neg2 b94) b286 b334 b330 b282 (neg2 b78) b4 b26
  have b11 : ¬ v 11 := u11x0 (d18426 v h) (neg2 b78) (neg2 b1) (neg2 b3) (neg2 b101) b548 (neg2 b86) (neg2 b94) b547 (neg2 b29) (neg2 b9)
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b177 : ¬ v 177 := u2x0 h.g10.c925 b11
  have b179 : v 179 := u6x2 (d9832 v h) b79 (neg2 b57) b177 b5 b178
  have b100 : v 100 := u2x1 h.g10.c929 (neg2 b179)
  have b15 : v 15 := u2x1 h.g10.c931 (neg2 b179)
  have b224 : ¬ v 224 := u2x0 h.g12.c1096 (neg2 b100)
  have b16 : ¬ v 16 := u4x3 h.g0.c7 (neg2 b1) (neg2 b15) (neg2 b3)
  have b223 : v 223 := u6x3 (d9864 v h) b80 (neg2 b73) b224 b20 b222
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  have b218 : v 218 := u6x2 (d9860 v h) b80 (neg2 b72) b219 b8 b217
  have b14 : ¬ v 14 := u4x1 h.g2.c185 (neg2 b6) (neg2 b19) (neg2 b23)
  exact u2x2 h.g12.c1080 (neg2 b218) b14

theorem d18429 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ v 253 ∨ v 218 ∨ v 219 ∨ ¬ v 102 ∨ v 81 ∨ v 21 ∨ v 26 ∨ ¬ v 19 ∨ v 178 ∨ ¬ v 208 ∨ v 79 ∨ v 443 ∨ ¬ v 68 ∨ v 5 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inl z))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b219 : ¬ v 219 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b178 : ¬ v 178 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b173 : ¬ v 173 := u5x4 (d7213 v h) (neg2 b476) b443 (neg2 b208) b444
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b153 : ¬ v 153 := u2x0 h.g9.c817 (neg2 b94)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b137 : v 137 := u4x1 (d10378 v h) (neg2 b62) b136 b138
  have b8 : v 8 := u6x0 (d17957 v h) b136 b218 b219 (neg2 b208) (neg2 b68)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b154 : v 154 := u20x2 (d18423 v h) b78 b35 (neg2 b102) b21 b26 (neg2 b19) b178 (neg2 b172) b138 b153 b79 b289 b337 b443 b5 (neg2 b29) b444 (neg2 b18) (neg2 b9)
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b99 : v 99 := u2x1 h.g9.c819 (neg2 b154)
  exact u2x2 h.g14.c1220 (neg2 b254) (neg2 b99)

theorem d18430 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 3 ∨ v 584 ∨ ¬ v 23 ∨ ¬ v 102 ∨ ¬ v 508 ∨ v 21 ∨ ¬ v 19 ∨ v 173 ∨ ¬ v 58 ∨ v 443 ∨ v 5 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b584 : ¬ v 584 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b17 : ¬ v 17 := u4x2 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b19)
  have b14 : ¬ v 14 := u4x1 h.g2.c185 (neg2 b6) (neg2 b19) (neg2 b23)
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b24 : ¬ v 24 := u4x3 h.g2.c186 (neg2 b6) (neg2 b16) (neg2 b19)
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b258 : v 258 := u6x5 (d9888 v h) b81 (neg2 b73) b259 b21 b257
  have b95 : v 95 := u2x1 h.g14.c1230 (neg2 b258)
  have b291 : ¬ v 291 := u3x0 h.g16.c1414 (neg2 b95) b35
  have b339 : ¬ v 339 := u3x0 h.g20.c1786 (neg2 b95) b35
  have b137 : ¬ v 137 := u12x1 (d18417 v h) (neg2 b102) b35 b339 b291 (neg2 b19) (neg2 b172) b289 b337 b443 b444 (neg2 b18)
  have b287 : v 287 := u11x0 (d18409 v h) b340 b17 (neg2 b3) b339 b61 (neg2 b172) b337 b443 b444 (neg2 b6)
  have b2 : v 2 := u4x0 (d15548 v h) b137 (neg2 b58) b138
  have b374 : ¬ v 374 := u3x0 h.g23.c2058 (neg2 b287) b5
  have b586 : v 586 := u6x2 (d10217 v h) b35 (neg2 b287) (neg2 b95) b584 b583
  have b13 : ¬ v 13 := u4x1 h.g0.c40 (neg2 b2) (neg2 b18) (neg2 b23)
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b359 : v 359 := u2x1 h.g36.c3155 (neg2 b586)
  exact u3x3 h.g23.c2070 (neg2 b375) (neg2 b359) b13

theorem d18431 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ ¬ v 508 ∨ ¬ v 27 ∨ ¬ v 19 ∨ v 20 ∨ ¬ v 208 ∨ v 79 ∨ v 443 ∨ ¬ v 68 ∨ v 5 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b282 : ¬ v 282 := u1x0 (d17285 v h) 
  have b330 : ¬ v 330 := u1x0 (d17295 v h) 
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b21 : ¬ v 21 := u4x1 h.g3.c323 (neg2 b19) (neg2 b27) (neg2 b29)
  have b26 : ¬ v 26 := u4x2 h.g3.c316 (neg2 b18) (neg2 b19) (neg2 b27)
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b173 : ¬ v 173 := u5x4 (d7213 v h) (neg2 b476) b443 (neg2 b208) b444
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b101 : ¬ v 101 := u16x0 (d18428 v h) (neg2 b102) (neg2 b508) (neg2 b27) (neg2 b19) b20 (neg2 b208) b79 b443 (neg2 b68) b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b223 : v 223 := u6x3 (d9864 v h) b80 (neg2 b73) b224 b20 b222
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  have b31 : ¬ v 31 := u4x3 h.g3.c325 (neg2 b19) (neg2 b23) (neg2 b27)
  have b14 : ¬ v 14 := u4x1 h.g2.c185 (neg2 b6) (neg2 b19) (neg2 b23)
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b584 : ¬ v 584 := u2x0 h.g36.c3138 b65
  have b78 : v 78 := u20x0 (d18429 v h) b253 b218 b219 (neg2 b102) b81 b21 b26 (neg2 b19) b178 (neg2 b208) b79 b443 (neg2 b68) b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b35 : v 35 := u16x0 (d18430 v h) (neg2 b3) b584 (neg2 b23) (neg2 b102) (neg2 b508) b21 (neg2 b19) b173 (neg2 b58) b443 b5 b444 (neg2 b18) (neg2 b6) b10
  have b8 : ¬ v 8 := u4x1 h.g2.c238 (neg2 b6) (neg2 b35) (neg2 b36)
  have b34 : ¬ v 34 := u4x2 h.g4.c344 (neg2 b18) (neg2 b19) (neg2 b35)
  have b217 : v 217 := u6x5 (d9860 v h) b80 (neg2 b72) b218 b219 b8
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b87 : v 87 := u2x1 h.g12.c1075 (neg2 b217)
  exact u9x9 (d5824 v h) (neg2 b87) (neg2 b94) b286 b334 b330 b282 (neg2 b78) b4 b26

theorem d18432 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ v 283 ∨ v 331 ∨ v 34 ∨ ¬ v 88 ∨ v 333 ∨ v 285 ∨ v 26 ∨ v 411 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inl z))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b285 : ¬ v 285 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b60 : ¬ v 60 := u3x1 h.g27.c2428 (neg2 b476) b26
  have b286 : ¬ v 286 := u3x0 h.g15.c1375 (neg2 b101) b26
  have b334 : ¬ v 334 := u3x0 h.g19.c1747 (neg2 b101) b26
  exact u11x11 (d14354 v h) (neg2 b88) b331 b283 (neg2 b62) b334 b286 b34 b333 b285 b411 b60

theorem d18433 (v : Nat → Prop) (h : Inputs v) : ¬ v 390 ∨ v 17 ∨ v 22 ∨ v 548 ∨ ¬ v 86 ∨ v 547 ∨ v 443 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b390 : v 390 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b335 : ¬ v 335 := u2x1 h.g23.c2091 (neg2 b390)
  have b323 : v 323 := u2x1 h.g23.c2090 (neg2 b390)
  have b445 : v 445 := u4x1 (d10342 v h) b335 b443 b444
  have b550 : ¬ v 550 := u3x0 h.g32.c2777 (neg2 b323) b17
  have b305 : ¬ v 305 := u3x1 h.g26.c2313 (neg2 b445) b22
  exact u5x5 (d10143 v h) b305 (neg2 b86) b548 b547 b550

theorem d18434 (v : Nat → Prop) (h : Inputs v) : ¬ v 252 ∨ ¬ v 19 ∨ v 548 ∨ v 173 ∨ v 443 ∨ ¬ v 68 ∨ v 59 ∨ v 5 ∨ v 444 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b252 : v 252 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b85 : ¬ v 85 := u2x1 h.g14.c1214 (neg2 b252)
  have b12 : v 12 := u2x1 h.g14.c1215 (neg2 b252)
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b22 : ¬ v 22 := u4x3 h.g2.c184 (neg2 b6) (neg2 b12) (neg2 b19)
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b17 : ¬ v 17 := u4x2 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b19)
  have b390 : ¬ v 390 := u8x0 (d18433 v h) b17 b22 b548 (neg2 b86) b547 b443 b444
  have b389 : v 389 := u5x4 (d9716 v h) b59 (neg2 b377) b390 b5
  have b275 : v 275 := u2x1 h.g23.c2087 (neg2 b389)
  have b445 : ¬ v 445 := u3x0 h.g26.c2309 (neg2 b275) b17
  have b550 : v 550 := u5x4 (d10477 v h) (neg2 b275) b17 (neg2 b86) b548
  have b353 : ¬ v 353 := u5x1 (d10347 v h) b22 b445 b443 b444
  exact u2x2 h.g32.c2776 (neg2 b550) b353

theorem d18435 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ v 78 ∨ ¬ v 27 ∨ ¬ v 19 ∨ v 20 ∨ ¬ v 208 ∨ v 79 ∨ v 443 ∨ ¬ v 68 ∨ v 5 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b173 : ¬ v 173 := u5x4 (d7213 v h) (neg2 b476) b443 (neg2 b208) b444
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b137 : v 137 := u4x1 (d10378 v h) (neg2 b62) b136 b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b26 : ¬ v 26 := u4x2 h.g3.c316 (neg2 b18) (neg2 b19) (neg2 b27)
  have b60 : ¬ v 60 := u3x1 h.g27.c2428 (neg2 b476) b26
  have b21 : ¬ v 21 := u4x1 h.g3.c323 (neg2 b19) (neg2 b27) (neg2 b29)
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b153 : ¬ v 153 := u2x0 h.g9.c817 (neg2 b94)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b508 : ¬ v 508 := u15x1 (d18431 v h) (neg2 b102) (neg2 b27) (neg2 b19) b20 (neg2 b208) b79 b443 (neg2 b68) b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b8 : v 8 := u9x0 (d15039 v h) b10 (neg2 b379) b508 b4 (neg2 b62) b507 (neg2 b85) b60
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b154 : v 154 := u20x2 (d18423 v h) b78 b35 (neg2 b102) b21 b26 (neg2 b19) b178 (neg2 b172) b138 b153 b79 b289 b337 b443 b5 (neg2 b29) b444 (neg2 b18) (neg2 b9)
  have b99 : v 99 := u2x1 h.g9.c819 (neg2 b154)
  have b243 : v 243 := u5x2 (d10005 v h) (neg2 b99) b10 b242 b241
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b291 : ¬ v 291 := u3x0 h.g16.c1414 (neg2 b95) b35
  have b339 : ¬ v 339 := u3x0 h.g20.c1786 (neg2 b95) b35
  exact u12x12 (d18417 v h) (neg2 b102) (neg2 b137) b35 b339 b291 (neg2 b19) (neg2 b172) b289 b337 b443 b444 (neg2 b18)

theorem d18436 (v : Nat → Prop) (h : Inputs v) : v 81 ∨ v 102 ∨ v 252 ∨ v 21 ∨ ¬ v 19 ∨ v 257 ∨ ¬ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : ¬ v 81 := fun z => rejected (Or.inl z)
  have b102 : ¬ v 102 := fun z => rejected (Or.inr (Or.inl z))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b257 : ¬ v 257 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b259 : ¬ v 259 := u2x0 h.g14.c1233 b102
  have b254 : ¬ v 254 := u2x0 h.g14.c1219 b102
  have b253 : v 253 := u6x5 (d9884 v h) b81 (neg2 b72) b254 b10 b252
  have b258 : v 258 := u6x5 (d9888 v h) b81 (neg2 b73) b259 b21 b257
  have b14 : v 14 := u2x1 h.g14.c1218 (neg2 b253)
  have b23 : v 23 := u2x1 h.g14.c1232 (neg2 b258)
  exact u4x4 h.g2.c185 (neg2 b6) (neg2 b14) (neg2 b19) (neg2 b23)

theorem d18437 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ v 252 ∨ ¬ v 27 ∨ ¬ v 19 ∨ v 20 ∨ ¬ v 208 ∨ v 79 ∨ v 443 ∨ ¬ v 68 ∨ v 5 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b26 : ¬ v 26 := u4x2 h.g3.c316 (neg2 b18) (neg2 b19) (neg2 b27)
  have b60 : ¬ v 60 := u3x1 h.g27.c2428 (neg2 b476) b26
  have b21 : ¬ v 21 := u4x1 h.g3.c323 (neg2 b19) (neg2 b27) (neg2 b29)
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b173 : ¬ v 173 := u5x4 (d7213 v h) (neg2 b476) b443 (neg2 b208) b444
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b137 : v 137 := u4x1 (d10378 v h) (neg2 b62) b136 b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b102 : ¬ v 102 := u15x0 (d18435 v h) b78 (neg2 b27) (neg2 b19) b20 (neg2 b208) b79 b443 (neg2 b68) b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b81 : v 81 := u8x0 (d18436 v h) b102 b252 b21 (neg2 b19) b257 (neg2 b6) b10
  have b508 : ¬ v 508 := u2x0 h.g29.c2552 (neg2 b81)
  have b584 : ¬ v 584 := u2x0 h.g36.c3139 (neg2 b81)
  have b8 : v 8 := u9x0 (d15039 v h) b10 (neg2 b379) b508 b4 (neg2 b62) b507 (neg2 b85) b60
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b39 : v 39 := u8x0 (d18419 v h) b584 (neg2 b95) b35 b508 (neg2 b58) b443 b444
  have b287 : ¬ v 287 := u9x0 (d18420 v h) (neg2 b39) b584 (neg2 b95) b35 b508 (neg2 b58) b5 (neg2 b9)
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b375 : ¬ v 375 := u3x0 h.g23.c2066 (neg2 b335) b5
  have b509 : v 509 := u5x2 (d10121 v h) b35 (neg2 b335) b508 b507
  have b614 : ¬ v 614 := u3x0 h.g39.c3455 (neg2 b335) b35
  have b586 : ¬ v 586 := u3x0 h.g36.c3158 (neg2 b335) b35
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b37 : v 37 := u7x2 (d10534 v h) (neg2 b299) (neg2 b81) b241 b614 b242 b586
  have b311 : v 311 := u5x0 (d10215 v h) b586 (neg2 b95) b584 b583
  exact u5x5 (d10812 v h) (neg2 b374) (neg2 b37) (neg2 b39) (neg2 b299) (neg2 b311)

theorem d18438 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ ¬ v 2 ∨ ¬ v 136 ∨ ¬ v 33 ∨ ¬ v 102 ∨ v 25 ∨ ¬ v 3 ∨ v 21 ∨ v 26 ∨ ¬ v 19 ∨ v 178 ∨ v 548 ∨ ¬ v 172 ∨ v 138 ∨ ¬ v 94 ∨ v 79 ∨ ¬ v 58 ∨ v 443 ∨ v 5 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b178 : ¬ v 178 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b17 : ¬ v 17 := u4x2 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b19)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b1 : v 1 := u7x0 (d18425 v h) b17 b25 (neg2 b101) (neg2 b86) (neg2 b94) (neg2 b58)
  have b81 : v 81 := u25x5 (d18427 v h) b35 (neg2 b1) (neg2 b3) (neg2 b101) (neg2 b102) b21 b26 (neg2 b19) b178 b548 (neg2 b172) b138 (neg2 b94) b79 b289 b337 b547 b443 b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b34 : ¬ v 34 := u4x3 h.g1.c85 (neg2 b1) (neg2 b2) (neg2 b33)
  exact u3x3 h.g8.c757 (neg2 b136) (neg2 b81) b34

theorem d18439 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ ¬ v 3 ∨ v 544 ∨ ¬ v 27 ∨ ¬ v 19 ∨ v 20 ∨ ¬ v 208 ∨ v 79 ∨ v 443 ∨ ¬ v 68 ∨ v 5 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b26 : ¬ v 26 := u4x2 h.g3.c316 (neg2 b18) (neg2 b19) (neg2 b27)
  have b60 : ¬ v 60 := u3x1 h.g27.c2428 (neg2 b476) b26
  have b21 : ¬ v 21 := u4x1 h.g3.c323 (neg2 b19) (neg2 b27) (neg2 b29)
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b193 : ¬ v 193 := u2x0 h.g11.c968 b93
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b548 : ¬ v 548 := u3x0 h.g32.c2764 (neg2 b62) b20
  have b173 : ¬ v 173 := u5x4 (d7213 v h) (neg2 b476) b443 (neg2 b208) b444
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b508 : ¬ v 508 := u15x1 (d18431 v h) (neg2 b102) (neg2 b27) (neg2 b19) b20 (neg2 b208) b79 b443 (neg2 b68) b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b33 : v 33 := u7x0 (d17801 v h) b5 b508 b444 b21 (neg2 b58) b443
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b192 : v 192 := u6x5 (d9844 v h) b79 (neg2 b75) b193 b194 b35
  have b85 : ¬ v 85 := u10x8 (d14451 v h) b4 b508 (neg2 b379) b10 (neg2 b62) b544 b507 b8 b60
  have b38 : v 38 := u2x1 h.g11.c967 (neg2 b192)
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b33) (neg2 b38)
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  have b2 : v 2 := u4x0 (d15548 v h) b137 (neg2 b58) b138
  have b217 : ¬ v 217 := u2x0 h.g12.c1077 b12
  have b101 : ¬ v 101 := u24x0 (d18438 v h) (neg2 b2) (neg2 b136) (neg2 b33) (neg2 b102) b25 (neg2 b3) b21 b26 (neg2 b19) b178 b548 (neg2 b172) b138 (neg2 b94) b79 (neg2 b58) b443 b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b218 : v 218 := u6x2 (d9860 v h) b80 (neg2 b72) b219 b8 b217
  have b223 : v 223 := u6x3 (d9864 v h) b80 (neg2 b73) b224 b20 b222
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  exact u4x4 h.g2.c185 (neg2 b6) (neg2 b14) (neg2 b19) (neg2 b23)

theorem d18440 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ v 20 ∨ ¬ v 208 ∨ v 79 ∨ ¬ v 68 ∨ v 59 ∨ ¬ v 378 ∨ v 5 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b548 : ¬ v 548 := u3x0 h.g32.c2764 (neg2 b62) b20
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b173 : ¬ v 173 := u5x4 (d7213 v h) (neg2 b476) b443 (neg2 b208) b444
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b27 : v 27 := u14x0 (d18421 v h) (neg2 b19) b20 (neg2 b208) b79 (neg2 b68) b59 (neg2 b378) b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b21 : ¬ v 21 := u4x1 h.g3.c323 (neg2 b19) (neg2 b27) (neg2 b29)
  have b252 : ¬ v 252 := u10x0 (d18434 v h) (neg2 b19) b548 b173 b443 (neg2 b68) b59 b5 b444 (neg2 b6)
  have b78 : v 78 := u15x0 (d18437 v h) b252 (neg2 b27) (neg2 b19) b20 (neg2 b208) b79 b443 (neg2 b68) b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b544 : ¬ v 544 := u2x0 h.g31.c2719 (neg2 b78)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b102 : ¬ v 102 := u16x0 (d18439 v h) (neg2 b3) b544 (neg2 b27) (neg2 b19) b20 (neg2 b208) b79 b443 (neg2 b68) b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b254 : ¬ v 254 := u2x0 h.g14.c1219 b102
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b81 : v 81 := u8x0 (d18436 v h) b102 b252 b21 (neg2 b19) b257 (neg2 b6) b10
  have b253 : v 253 := u6x5 (d9885 v h) (neg2 b78) (neg2 b72) b254 b10 b252
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b508 : ¬ v 508 := u2x0 h.g29.c2552 (neg2 b81)
  have b584 : ¬ v 584 := u2x0 h.g36.c3139 (neg2 b81)
  have b33 : v 33 := u3x2 h.g7.c619 (neg2 b68) (neg2 b81)
  have b14 : v 14 := u2x1 h.g14.c1218 (neg2 b253)
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b39 : ¬ v 39 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b33)
  exact u8x8 (d18419 v h) b39 b584 (neg2 b95) b35 b508 (neg2 b58) b443 b444

theorem d18441 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 19 ∨ v 93 ∨ ¬ v 86 ∨ ¬ v 94 ∨ v 79 ∨ ¬ v 58 ∨ v 443 ∨ v 5 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b100 : ¬ v 100 := u11x0 (d6446 v h) (neg2 b94) b336 b288 b289 b337 b443 b19 (neg2 b86) b444 b27
  exact u8x8 (d17778 v h) b93 b79 b100 b27 b5 (neg2 b29) (neg2 b58) (neg2 b9)

theorem d18442 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 81 ∨ ¬ v 102 ∨ v 252 ∨ ¬ v 27 ∨ v 19 ∨ ¬ v 172 ∨ v 79 ∨ v 289 ∨ v 337 ∨ ¬ v 377 ∨ v 443 ∨ v 59 ∨ v 5 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b77 : v 77 := u1x0 (d17293 v h) 
  have b76 : v 76 := u1x0 (d17277 v h) 
  have b95 : ¬ v 95 := u9x0 (d18333 v h) b35 b19 (neg2 b102) b79 b289 b337 b443 b444
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b268 : ¬ v 268 := u2x0 h.g14.c1258 b95
  have b273 : ¬ v 273 := u2x0 h.g14.c1272 b95
  have b267 : ¬ v 267 := u2x0 h.g14.c1255 b88
  have b272 : ¬ v 272 := u2x0 h.g14.c1269 b88
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b51 : ¬ v 51 := u9x0 (d14239 v h) (neg2 b16) b273 (neg2 b29) b81 (neg2 b27) (neg2 b77) b272 (neg2 b6)
  have b390 : ¬ v 390 := u2x0 h.g23.c2092 b51
  have b389 : v 389 := u5x4 (d9716 v h) b59 (neg2 b377) b390 b5
  have b43 : v 43 := u2x1 h.g23.c2089 (neg2 b389)
  have b45 : ¬ v 45 := u4x3 h.g5.c463 (neg2 b27) (neg2 b29) (neg2 b43)
  have b48 : ¬ v 48 := u4x3 h.g3.c270 (neg2 b6) (neg2 b16) (neg2 b43)
  have b269 : v 269 := u6x5 (d9896 v h) b81 (neg2 b76) b268 b267 b45
  exact u2x2 h.g14.c1263 (neg2 b269) b48

theorem d18443 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 3 ∨ v 158 ∨ ¬ v 35 ∨ v 544 ∨ ¬ v 508 ∨ v 159 ∨ ¬ v 85 ∨ v 78 ∨ ¬ v 58 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b60 : ¬ v 60 := u3x1 h.g29.c2554 (neg2 b508) b34
  have b157 : v 157 := u6x4 (d9820 v h) b78 (neg2 b75) b158 b159 b34
  have b12 : v 12 := u6x1 (d15775 v h) b544 (neg2 b85) b3 (neg2 b58) b60
  have b38 : v 38 := u2x1 h.g9.c829 (neg2 b157)
  exact u4x4 h.g2.c240 (neg2 b6) (neg2 b12) (neg2 b35) (neg2 b38)

theorem d18444 (v : Nat → Prop) (h : Inputs v) : ¬ v 154 ∨ ¬ v 35 ∨ v 612 ∨ ¬ v 102 ∨ ¬ v 85 ∨ ¬ v 27 ∨ ¬ v 58 ∨ ¬ v 29 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b154 : v 154 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b99 : v 99 := u2x1 h.g9.c819 (neg2 b154)
  have b32 : v 32 := u2x1 h.g9.c821 (neg2 b154)
  have b243 : v 243 := u5x2 (d10005 v h) (neg2 b99) b10 b242 b241
  have b15 : ¬ v 15 := u4x1 h.g0.c81 (neg2 b9) (neg2 b29) (neg2 b32)
  have b16 : ¬ v 16 := u4x1 h.g2.c214 (neg2 b6) (neg2 b27) (neg2 b32)
  have b40 : ¬ v 40 := u4x3 h.g5.c438 (neg2 b27) (neg2 b32) (neg2 b35)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b367 : ¬ v 367 := u3x0 h.g22.c1995 (neg2 b58) b15
  have b319 : ¬ v 319 := u3x0 h.g18.c1623 (neg2 b58) b15
  have b369 : ¬ v 369 := u3x0 h.g22.c2013 (neg2 b95) b40
  have b321 : ¬ v 321 := u3x0 h.g18.c1641 (neg2 b95) b40
  exact u8x8 (d17998 v h) b16 b612 b369 b321 b319 b367 (neg2 b102) (neg2 b85)

theorem d18445 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 154 ∨ v 158 ∨ ¬ v 35 ∨ v 544 ∨ ¬ v 508 ∨ v 159 ∨ ¬ v 85 ∨ v 78 ∨ ¬ v 27 ∨ v 153 ∨ ¬ v 68 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inl z))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b34 : v 34 := u11x0 (d18443 v h) b3 b158 (neg2 b35) b544 (neg2 b508) b159 (neg2 b85) b78 (neg2 b58) (neg2 b6)
  have b26 : v 26 := u8x3 (d18422 v h) b3 b154 b544 (neg2 b27) b153 (neg2 b68) (neg2 b6)
  exact u4x4 h.g5.c428 (neg2 b26) (neg2 b27) (neg2 b34) (neg2 b35)

theorem d18446 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 95 ∨ ¬ v 35 ∨ ¬ v 102 ∨ ¬ v 27 ∨ v 548 ∨ ¬ v 86 ∨ ¬ v 58 ∨ ¬ v 29 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b306 : ¬ v 306 := u1x0 (d17290 v h) 
  have b354 : ¬ v 354 := u1x0 (d17300 v h) 
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b11 : ¬ v 11 := u4x1 h.g0.c79 (neg2 b9) (neg2 b29) (neg2 b30)
  have b38 : ¬ v 38 := u4x3 h.g5.c436 (neg2 b27) (neg2 b30) (neg2 b35)
  have b307 : ¬ v 307 := u3x0 h.g17.c1531 (neg2 b58) b11
  have b355 : ¬ v 355 := u3x0 h.g21.c1903 (neg2 b58) b11
  have b358 : ¬ v 358 := u3x0 h.g22.c1929 (neg2 b102) b38
  have b310 : ¬ v 310 := u3x0 h.g17.c1557 (neg2 b102) b38
  have b305 : ¬ v 305 := u6x3 (d10048 v h) b38 (neg2 b95) b310 b307 b306
  have b353 : ¬ v 353 := u6x4 (d10102 v h) b38 (neg2 b95) b354 b355 b358
  have b550 : v 550 := u5x4 (d10143 v h) b305 (neg2 b86) b548 b547
  exact u2x2 h.g32.c2776 (neg2 b550) b353

theorem d18447 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ ¬ v 3 ∨ v 154 ∨ ¬ v 35 ∨ v 81 ∨ ¬ v 102 ∨ v 78 ∨ ¬ v 27 ∨ v 19 ∨ v 20 ∨ ¬ v 208 ∨ v 289 ∨ v 337 ∨ ¬ v 58 ∨ v 443 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b173 : ¬ v 173 := u5x4 (d7213 v h) (neg2 b476) b443 (neg2 b208) b444
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b137 : v 137 := u4x1 (d10378 v h) (neg2 b62) b136 b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b17 : v 17 := u7x0 (d18278 v h) b19 (neg2 b86) b20 (neg2 b58) b443 b444
  have b548 : ¬ v 548 := u3x0 h.g32.c2764 (neg2 b62) b20
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b153 : ¬ v 153 := u2x0 h.g9.c817 (neg2 b94)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b95 : v 95 := u8x0 (d18302 v h) b81 (neg2 b17) b257 b21 (neg2 b3) b252 b10
  have b30 : ¬ v 30 := u10x0 (d18446 v h) (neg2 b95) (neg2 b35) (neg2 b102) (neg2 b27) b548 (neg2 b86) (neg2 b58) (neg2 b29) (neg2 b9)
  have b152 : ¬ v 152 := u2x0 h.g9.c815 b30
  have b26 : v 26 := u6x5 (d9817 v h) b78 (neg2 b74) b154 b153 b152
  have b2 : ¬ v 2 := u4x0 h.g0.c66 (neg2 b9) (neg2 b26) (neg2 b29)
  have b283 : ¬ v 283 := u3x0 h.g15.c1351 (neg2 b58) b2
  have b331 : ¬ v 331 := u3x0 h.g19.c1723 (neg2 b58) b2
  exact u19x19 (d18304 v h) (neg2 b86) b331 b283 b21 (neg2 b26) b19 b78 (neg2 b3) (neg2 b85) (neg2 b27) b20 (neg2 b102) b289 b337 (neg2 b58) b443 b444 (neg2 b6) b10

theorem d18448 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 102 ∨ v 78 ∨ v 19 ∨ v 20 ∨ ¬ v 208 ∨ v 79 ∨ v 443 ∨ ¬ v 68 ∨ v 59 ∨ v 5 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b173 : ¬ v 173 := u5x4 (d7213 v h) (neg2 b476) b443 (neg2 b208) b444
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b137 : v 137 := u4x1 (d10378 v h) (neg2 b62) b136 b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b27 : v 27 := u12x0 (d18441 v h) b19 b93 (neg2 b86) (neg2 b94) b79 (neg2 b58) b443 b5 (neg2 b29) b444 (neg2 b9)
  have b17 : v 17 := u7x0 (d18278 v h) b19 (neg2 b86) b20 (neg2 b58) b443 b444
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b153 : ¬ v 153 := u2x0 h.g9.c817 (neg2 b94)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b612 : ¬ v 612 := u3x0 (d13544 v h) (neg2 b508) (neg2 b476)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b35 : v 35 := u18x0 (d18442 v h) b81 (neg2 b102) b252 (neg2 b27) b19 (neg2 b172) b79 b289 b337 (neg2 b377) b443 b59 b5 (neg2 b29) b444 (neg2 b6) b10
  have b8 : ¬ v 8 := u4x1 h.g2.c238 (neg2 b6) (neg2 b35) (neg2 b36)
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b154 : ¬ v 154 := u10x0 (d18444 v h) (neg2 b35) b612 (neg2 b102) (neg2 b85) (neg2 b27) (neg2 b58) (neg2 b29) (neg2 b6) (neg2 b9)
  have b3 : v 3 := u13x0 (d18445 v h) b154 b158 (neg2 b35) b544 (neg2 b508) b159 (neg2 b85) b78 (neg2 b27) b153 (neg2 b68) (neg2 b6)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b21 : v 21 := u19x0 (d18447 v h) (neg2 b3) b154 (neg2 b35) b81 (neg2 b102) b78 (neg2 b27) b19 b20 (neg2 b208) b289 b337 (neg2 b58) b443 (neg2 b29) b444 (neg2 b6) (neg2 b9)
  have b2 : ¬ v 2 := u4x0 h.g0.c38 (neg2 b9) (neg2 b18) (neg2 b21)
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b283 : ¬ v 283 := u3x0 h.g15.c1351 (neg2 b58) b2
  have b331 : ¬ v 331 := u3x0 h.g19.c1723 (neg2 b58) b2
  have b101 : ¬ v 101 := u8x3 (d18108 v h) b26 b4 (neg2 b94) (neg2 b85) b331 b283 b411
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b218 : v 218 := u6x2 (d9860 v h) b80 (neg2 b72) b219 b8 b217
  have b223 : v 223 := u6x3 (d9864 v h) b80 (neg2 b73) b224 b20 b222
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  exact u4x4 h.g2.c174 (neg2 b3) (neg2 b14) (neg2 b17) (neg2 b23)

theorem d18449 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ v 78 ∨ v 19 ∨ v 20 ∨ ¬ v 208 ∨ v 79 ∨ v 443 ∨ ¬ v 68 ∨ v 59 ∨ v 5 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b173 : ¬ v 173 := u5x4 (d7213 v h) (neg2 b476) b443 (neg2 b208) b444
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b137 : v 137 := u4x1 (d10378 v h) (neg2 b62) b136 b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b27 : v 27 := u12x0 (d18441 v h) b19 b93 (neg2 b86) (neg2 b94) b79 (neg2 b58) b443 b5 (neg2 b29) b444 (neg2 b9)
  have b17 : v 17 := u7x0 (d18278 v h) b19 (neg2 b86) b20 (neg2 b58) b443 b444
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b508 : ¬ v 508 := u16x0 (d18448 v h) (neg2 b102) b78 b19 b20 (neg2 b208) b79 b443 (neg2 b68) b59 b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b21 : v 21 := u12x5 (d13453 v h) b20 b547 b508 b443 b575 b444 b19 (neg2 b86) b507 (neg2 b62) (neg2 b75)
  have b2 : ¬ v 2 := u4x0 h.g0.c38 (neg2 b9) (neg2 b18) (neg2 b21)
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b60 : ¬ v 60 := u3x1 h.g27.c2428 (neg2 b476) b26
  have b33 : v 33 := u7x5 (d15182 v h) b2 b508 (neg2 b379) b60 b10 b373
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b37 : ¬ v 37 := u4x3 h.g4.c340 (neg2 b17) (neg2 b21) (neg2 b33)
  have b612 : v 612 := u10x3 (d14012 v h) (neg2 b102) (neg2 b379) b508 b34 b37 b10 b411 b507 b60
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b81 : ¬ v 81 := u2x1 h.g39.c3436 (neg2 b612)
  have b32 : v 32 := u3x2 h.g28.c2433 (neg2 b476) (neg2 b66)
  have b35 : v 35 := u18x0 (d18442 v h) b81 (neg2 b102) b252 (neg2 b27) b19 (neg2 b172) b79 b289 b337 (neg2 b377) b443 b59 b5 (neg2 b29) b444 (neg2 b6) b10
  have b16 : ¬ v 16 := u4x1 h.g2.c214 (neg2 b6) (neg2 b27) (neg2 b32)
  have b8 : ¬ v 8 := u4x1 h.g2.c238 (neg2 b6) (neg2 b35) (neg2 b36)
  have b3 : ¬ v 3 := u4x0 h.g2.c226 (neg2 b6) (neg2 b33) (neg2 b35)
  have b544 : ¬ v 544 := u3x0 h.g31.c2726 (neg2 b66) b16
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b12 : v 12 := u6x1 (d15775 v h) b544 (neg2 b85) b3 (neg2 b58) b60
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b38 : ¬ v 38 := u4x3 h.g2.c240 (neg2 b6) (neg2 b12) (neg2 b35)
  have b157 : v 157 := u6x4 (d9820 v h) b78 (neg2 b75) b158 b159 b34
  exact u2x2 h.g9.c829 (neg2 b157) b38

theorem d18450 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 3 ∨ ¬ v 14 ∨ v 544 ∨ ¬ v 85 ∨ ¬ v 27 ∨ v 20 ∨ v 222 ∨ v 153 ∨ ¬ v 68 ∨ v 59 ∨ v 5 ∨ ¬ v 29 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b382 : v 382 := u2x0 h.g37.c3248 (neg2 b58)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b60 : ¬ v 60 := u3x1 h.g27.c2428 (neg2 b476) b26
  have b154 : v 154 := u8x1 (d18422 v h) b3 b544 b26 (neg2 b27) b153 (neg2 b68) (neg2 b6)
  have b32 : v 32 := u2x1 h.g9.c821 (neg2 b154)
  have b101 : ¬ v 101 := u2x1 h.g9.c820 (neg2 b154)
  have b15 : ¬ v 15 := u4x1 h.g0.c81 (neg2 b9) (neg2 b29) (neg2 b32)
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b223 : v 223 := u6x3 (d9864 v h) b80 (neg2 b73) b224 b20 b222
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  have b4 : ¬ v 4 := u4x0 h.g2.c180 (neg2 b14) (neg2 b18) (neg2 b23)
  have b323 : ¬ v 323 := u7x0 (d18341 v h) b4 b544 b60 (neg2 b85) b3 b543
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b410 : ¬ v 410 := u2x0 h.g24.c2145 b323
  have b389 : v 389 := u5x4 (d9716 v h) b59 (neg2 b377) b390 b5
  have b409 : v 409 := u5x2 (d9726 v h) b59 (neg2 b382) b410 b15
  have b43 : v 43 := u2x1 h.g23.c2089 (neg2 b389)
  have b48 : v 48 := u2x1 h.g24.c2144 (neg2 b409)
  exact u4x4 h.g5.c466 (neg2 b27) (neg2 b32) (neg2 b43) (neg2 b48)

theorem d18451 (v : Nat → Prop) (h : Inputs v) : v 60 ∨ v 608 ∨ ¬ v 101 ∨ v 25 ∨ v 4 ∨ v 3 ∨ v 544 ∨ ¬ v 85 ∨ ¬ v 27 ∨ ¬ v 58 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : ¬ v 60 := fun z => rejected (Or.inl z)
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inl z))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b12 : v 12 := u6x1 (d15775 v h) b544 (neg2 b85) b3 (neg2 b58) b60
  have b323 : ¬ v 323 := u7x0 (d18341 v h) b4 b544 b60 (neg2 b85) b3 b543
  have b30 : ¬ v 30 := u4x3 h.g2.c212 (neg2 b6) (neg2 b12) (neg2 b27)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b610 : v 610 := u6x4 (d4432 v h) (neg2 b58) b375 b608 b25 (neg2 b101)
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b353 : ¬ v 353 := u3x1 h.g38.c3417 (neg2 b610) b30
  have b546 : v 546 := u5x2 (d10476 v h) b3 (neg2 b275) b544 (neg2 b85)
  exact u2x2 h.g31.c2735 (neg2 b546) b353

theorem d18452 (v : Nat → Prop) (h : Inputs v) : ¬ v 287 ∨ v 33 ∨ v 35 ∨ v 584 ∨ ¬ v 95 ∨ v 583 ∨ ¬ v 377 ∨ v 59 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b584 : ¬ v 584 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b389 : ¬ v 389 := u2x0 h.g23.c2088 (neg2 b287)
  have b586 : v 586 := u6x2 (d10217 v h) b35 (neg2 b287) (neg2 b95) b584 b583
  have b390 : v 390 := u5x2 (d9716 v h) b59 (neg2 b377) b5 b389
  have b323 : ¬ v 323 := u3x1 h.g36.c3156 (neg2 b586) b33
  exact u2x2 h.g23.c2090 (neg2 b390) b323

theorem d18453 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 26 ∨ v 35 ∨ v 584 ∨ ¬ v 63 ∨ ¬ v 95 ∨ ¬ v 17 ∨ v 583 ∨ ¬ v 377 ∨ v 443 ∨ v 59 ∨ v 5 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b584 : ¬ v 584 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b37 : ¬ v 37 := u4x3 h.g5.c430 (neg2 b26) (neg2 b29) (neg2 b34)
  have b33 : ¬ v 33 := u4x2 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b34)
  have b287 : ¬ v 287 := u9x0 (d18452 v h) b33 b35 b584 (neg2 b95) b583 (neg2 b377) b59 b5
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b390 : ¬ v 390 := u2x0 h.g23.c2091 (neg2 b335)
  have b614 : ¬ v 614 := u3x0 h.g39.c3455 (neg2 b335) b35
  have b586 : ¬ v 586 := u3x0 h.g36.c3158 (neg2 b335) b35
  have b389 : v 389 := u5x4 (d9716 v h) b59 (neg2 b377) b390 b5
  have b275 : ¬ v 275 := u6x4 (d15547 v h) (neg2 b63) b586 b37 b614 b33
  exact u2x2 h.g23.c2087 (neg2 b389) b275

theorem d18454 (v : Nat → Prop) (h : Inputs v) : ¬ v 608 ∨ ¬ v 508 := by
  apply Classical.byContradiction
  intro rejected
  have b608 : v 608 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b66 : v 66 := u2x1 h.g38.c3394 (neg2 b608)
  have b28 : v 28 := u3x2 h.g38.c3399 (neg2 b608) (neg2 b62)
  have b32 : v 32 := u3x2 h.g28.c2433 (neg2 b476) (neg2 b66)
  have b40 : v 40 := u3x2 h.g29.c2559 (neg2 b508) (neg2 b66)
  exact u4x4 h.g5.c442 (neg2 b28) (neg2 b32) (neg2 b36) (neg2 b40)

theorem d18455 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 35 ∨ ¬ v 14 ∨ ¬ v 508 ∨ ¬ v 95 ∨ ¬ v 85 ∨ ¬ v 27 ∨ ¬ v 17 ∨ v 20 ∨ ¬ v 208 ∨ v 443 ∨ ¬ v 68 ∨ v 59 ∨ v 5 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b31 : ¬ v 31 := u4x3 h.g2.c213 (neg2 b6) (neg2 b14) (neg2 b27)
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b584 : ¬ v 584 := u2x0 h.g36.c3138 b65
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b173 : ¬ v 173 := u5x4 (d7213 v h) (neg2 b476) b443 (neg2 b208) b444
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b153 : ¬ v 153 := u2x0 h.g9.c817 (neg2 b94)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b26 : v 26 := u16x0 (d18450 v h) b3 (neg2 b14) b544 (neg2 b85) (neg2 b27) b20 b222 b153 (neg2 b68) b59 b5 (neg2 b29) (neg2 b18) (neg2 b6) (neg2 b9)
  have b2 : ¬ v 2 := u4x0 h.g0.c66 (neg2 b9) (neg2 b26) (neg2 b29)
  have b4 : ¬ v 4 := u4x0 h.g2.c204 (neg2 b6) (neg2 b26) (neg2 b27)
  have b34 : ¬ v 34 := u15x0 (d18453 v h) (neg2 b26) b35 b584 (neg2 b63) (neg2 b95) (neg2 b17) b583 (neg2 b377) b443 b59 b5 (neg2 b29) b444 (neg2 b18)
  have b60 : ¬ v 60 := u3x1 h.g29.c2554 (neg2 b508) b34
  have b323 : ¬ v 323 := u7x0 (d18341 v h) b4 b544 b60 (neg2 b85) b3 b543
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b385 : v 385 := u5x2 (d9714 v h) b59 (neg2 b376) b386 b2
  have b389 : v 389 := u5x4 (d9716 v h) b59 (neg2 b377) b390 b5
  have b42 : v 42 := u2x1 h.g23.c2078 (neg2 b385)
  have b43 : v 43 := u2x1 h.g23.c2089 (neg2 b389)
  exact u4x4 h.g5.c456 (neg2 b26) (neg2 b27) (neg2 b42) (neg2 b43)

theorem d18456 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 14 ∨ v 81 ∨ v 259 ∨ ¬ v 85 ∨ ¬ v 17 ∨ v 20 ∨ v 257 ∨ v 222 ∨ ¬ v 94 ∨ ¬ v 58 ∨ ¬ v 29 ∨ ¬ v 18 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b259 : ¬ v 259 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b257 : ¬ v 257 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b23 : ¬ v 23 := u4x3 h.g2.c174 (neg2 b3) (neg2 b14) (neg2 b17)
  have b223 : ¬ v 223 := u2x0 h.g12.c1094 b23
  have b258 : ¬ v 258 := u2x0 h.g14.c1232 b23
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b21 : v 21 := u6x3 (d9888 v h) b81 (neg2 b73) b259 b257 b258
  have b101 : v 101 := u2x1 h.g12.c1095 (neg2 b224)
  have b2 : ¬ v 2 := u4x0 h.g0.c38 (neg2 b9) (neg2 b18) (neg2 b21)
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b283 : ¬ v 283 := u3x0 h.g15.c1351 (neg2 b58) b2
  have b331 : ¬ v 331 := u3x0 h.g19.c1723 (neg2 b58) b2
  exact u8x8 (d18108 v h) b26 b4 (neg2 b94) (neg2 b101) (neg2 b85) b331 b283 b411

theorem d18457 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 95 ∨ v 259 ∨ v 254 ∨ ¬ v 85 ∨ ¬ v 27 ∨ ¬ v 17 ∨ v 20 ∨ ¬ v 208 ∨ v 443 ∨ ¬ v 68 ∨ v 59 ∨ v 5 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b259 : ¬ v 259 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b254 : ¬ v 254 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b173 : ¬ v 173 := u5x4 (d7213 v h) (neg2 b476) b443 (neg2 b208) b444
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b153 : ¬ v 153 := u2x0 h.g9.c817 (neg2 b94)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b253 : v 253 := u6x5 (d9884 v h) b81 (neg2 b72) b254 b10 b252
  have b14 : v 14 := u2x1 h.g14.c1218 (neg2 b253)
  have b3 : ¬ v 3 := u14x0 (d18456 v h) (neg2 b14) b81 b259 (neg2 b85) (neg2 b17) b20 b257 b222 (neg2 b94) (neg2 b58) (neg2 b29) (neg2 b18) (neg2 b9)
  have b26 : v 26 := u16x0 (d18450 v h) b3 (neg2 b14) b544 (neg2 b85) (neg2 b27) b20 b222 b153 (neg2 b68) b59 b5 (neg2 b29) (neg2 b18) (neg2 b6) (neg2 b9)
  have b35 : v 35 := u19x1 (d18455 v h) b3 (neg2 b14) (neg2 b508) (neg2 b95) (neg2 b85) (neg2 b27) (neg2 b17) b20 (neg2 b208) b443 (neg2 b68) b59 b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b2 : ¬ v 2 := u4x0 h.g0.c66 (neg2 b9) (neg2 b26) (neg2 b29)
  have b4 : ¬ v 4 := u4x0 h.g2.c204 (neg2 b6) (neg2 b26) (neg2 b27)
  have b34 : ¬ v 34 := u4x2 h.g5.c428 (neg2 b26) (neg2 b27) (neg2 b35)
  have b60 : ¬ v 60 := u3x1 h.g29.c2554 (neg2 b508) b34
  have b323 : ¬ v 323 := u7x0 (d18341 v h) b4 b544 b60 (neg2 b85) b3 b543
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b385 : v 385 := u5x2 (d9714 v h) b59 (neg2 b376) b386 b2
  have b389 : v 389 := u5x4 (d9716 v h) b59 (neg2 b377) b390 b5
  have b42 : v 42 := u2x1 h.g23.c2078 (neg2 b385)
  have b43 : v 43 := u2x1 h.g23.c2089 (neg2 b389)
  exact u4x4 h.g5.c456 (neg2 b26) (neg2 b27) (neg2 b42) (neg2 b43)

theorem d18458 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ v 35 ∨ v 3 ∨ v 26 ∨ v 508 ∨ ¬ v 95 ∨ ¬ v 85 ∨ ¬ v 27 ∨ v 20 ∨ ¬ v 208 ∨ v 443 ∨ ¬ v 68 ∨ v 59 ∨ v 5 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b173 : ¬ v 173 := u5x4 (d7213 v h) (neg2 b476) b443 (neg2 b208) b444
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b153 : ¬ v 153 := u2x0 h.g9.c817 (neg2 b94)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b31 : ¬ v 31 := u4x3 h.g2.c213 (neg2 b6) (neg2 b14) (neg2 b27)
  have b544 : v 544 := u16x3 (d18450 v h) b26 b3 (neg2 b14) (neg2 b85) (neg2 b27) b20 b222 b153 (neg2 b68) b59 b5 (neg2 b29) (neg2 b18) (neg2 b6) (neg2 b9)
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b8 : v 8 := u3x2 h.g31.c2723 (neg2 b544) (neg2 b62)
  have b584 : ¬ v 584 := u2x0 h.g36.c3138 b65
  have b39 : ¬ v 39 := u4x3 h.g3.c245 (neg2 b8) (neg2 b14) (neg2 b36)
  exact u8x8 (d18419 v h) b39 b584 (neg2 b95) b35 b508 (neg2 b58) b443 b444

theorem d18459 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 3 ∨ v 37 ∨ v 26 ∨ v 508 ∨ ¬ v 95 ∨ v 254 ∨ ¬ v 85 ∨ ¬ v 27 ∨ v 20 ∨ ¬ v 208 ∨ v 443 ∨ ¬ v 68 ∨ v 59 ∨ v 5 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b254 : ¬ v 254 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b14 : ¬ v 14 := u19x0 (d18458 v h) b35 b3 b26 b508 (neg2 b95) (neg2 b85) (neg2 b27) b20 (neg2 b208) b443 (neg2 b68) b59 b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b81 : v 81 := u6x0 (d9884 v h) (neg2 b72) b254 b10 b252 b253
  have b584 : ¬ v 584 := u2x0 h.g36.c3139 (neg2 b81)
  have b39 : v 39 := u8x0 (d18419 v h) b584 (neg2 b95) b35 b508 (neg2 b58) b443 b444
  have b287 : ¬ v 287 := u9x0 (d18420 v h) (neg2 b39) b584 (neg2 b95) b35 b508 (neg2 b58) b5 (neg2 b9)
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b509 : v 509 := u5x2 (d10121 v h) b35 (neg2 b335) b508 b507
  have b614 : ¬ v 614 := u3x0 h.g39.c3455 (neg2 b335) b35
  have b586 : ¬ v 586 := u3x0 h.g36.c3158 (neg2 b335) b35
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  exact u7x7 (d10534 v h) (neg2 b299) (neg2 b81) b37 b241 b614 b242 b586

theorem d18460 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 37 ∨ v 26 ∨ v 508 ∨ ¬ v 95 ∨ v 254 ∨ ¬ v 85 ∨ ¬ v 27 ∨ v 20 ∨ ¬ v 208 ∨ v 443 ∨ ¬ v 68 ∨ v 59 ∨ v 5 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b254 : ¬ v 254 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b173 : ¬ v 173 := u5x4 (d7213 v h) (neg2 b476) b443 (neg2 b208) b444
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b153 : ¬ v 153 := u2x0 h.g9.c817 (neg2 b94)
  have b35 : v 35 := u20x0 (d18459 v h) b3 b37 b26 b508 (neg2 b95) b254 (neg2 b85) (neg2 b27) b20 (neg2 b208) b443 (neg2 b68) b59 b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b8 : ¬ v 8 := u4x1 h.g2.c238 (neg2 b6) (neg2 b35) (neg2 b36)
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b14 : ¬ v 14 := u16x2 (d18450 v h) b26 b3 b544 (neg2 b85) (neg2 b27) b20 b222 b153 (neg2 b68) b59 b5 (neg2 b29) (neg2 b18) (neg2 b6) (neg2 b9)
  have b154 : v 154 := u8x1 (d18422 v h) b3 b544 b26 (neg2 b27) b153 (neg2 b68) (neg2 b6)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b99 : v 99 := u2x1 h.g9.c819 (neg2 b154)
  have b219 : v 219 := u6x3 (d9860 v h) b80 (neg2 b72) b218 b8 b217
  exact u2x2 h.g12.c1082 (neg2 b219) (neg2 b99)

theorem d18461 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ v 19 ∨ v 20 ∨ ¬ v 208 ∨ v 79 ∨ v 443 ∨ ¬ v 68 ∨ v 59 ∨ v 5 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b173 : ¬ v 173 := u5x4 (d7213 v h) (neg2 b476) b443 (neg2 b208) b444
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b27 : v 27 := u12x0 (d18441 v h) b19 b93 (neg2 b86) (neg2 b94) b79 (neg2 b58) b443 b5 (neg2 b29) b444 (neg2 b9)
  have b17 : v 17 := u7x0 (d18278 v h) b19 (neg2 b86) b20 (neg2 b58) b443 b444
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b137 : v 137 := u4x1 (d10378 v h) (neg2 b62) b136 b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b102 : ¬ v 102 := u15x0 (d18449 v h) b78 b19 b20 (neg2 b208) b79 b443 (neg2 b68) b59 b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b254 : ¬ v 254 := u2x0 h.g14.c1219 b102
  have b259 : ¬ v 259 := u2x0 h.g14.c1233 b102
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b508 : ¬ v 508 := u18x0 (d18457 v h) (neg2 b95) b259 b254 (neg2 b85) (neg2 b27) (neg2 b17) b20 (neg2 b208) b443 (neg2 b68) b59 b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b21 : v 21 := u12x5 (d13453 v h) b20 b547 b508 b443 b575 b444 b19 (neg2 b86) b507 (neg2 b62) (neg2 b75)
  have b2 : ¬ v 2 := u4x0 h.g0.c38 (neg2 b9) (neg2 b18) (neg2 b21)
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b60 : ¬ v 60 := u3x1 h.g27.c2428 (neg2 b476) b26
  have b33 : v 33 := u7x5 (d15182 v h) b2 b508 (neg2 b379) b60 b10 b373
  have b37 : ¬ v 37 := u4x3 h.g4.c340 (neg2 b17) (neg2 b21) (neg2 b33)
  have b3 : v 3 := u19x0 (d18460 v h) b37 b26 b508 (neg2 b95) b254 (neg2 b85) (neg2 b27) b20 (neg2 b208) b443 (neg2 b68) b59 b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  exact u9x9 (d15039 v h) b8 b10 (neg2 b379) b508 b4 (neg2 b62) b507 (neg2 b85) b60

theorem d18462 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ v 179 ∨ ¬ v 29 ∨ v 208 ∨ v 27 ∨ v 444 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b69 : v 69 := u9x5 (d18405 v h) b208 b79 b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  exact u7x7 (d18188 v h) b79 b179 b27 b5 b208 (neg2 b69) (neg2 b9)

theorem d18463 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ v 26 ∨ v 78 ∨ ¬ v 79 ∨ v 144 ∨ v 179 ∨ ¬ v 101 ∨ ¬ v 29 ∨ ¬ v 68 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b144 : ¬ v 144 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b152 : ¬ v 152 := u2x0 h.g9.c813 b85
  have b142 : ¬ v 142 := u2x0 h.g9.c785 b85
  have b138 : v 138 := u4x3 (d10387 v h) (neg2 b68) b137 b136
  have b153 : v 153 := u6x3 (d9817 v h) b78 (neg2 b74) b154 b152 b26
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b31 : v 31 := u2x1 h.g9.c818 (neg2 b153)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b13 : ¬ v 13 := u4x1 h.g0.c80 (neg2 b9) (neg2 b29) (neg2 b31)
  have b143 : ¬ v 143 := u2x0 h.g9.c790 b13
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b2 : v 2 := u6x4 (d9809 v h) (neg2 b58) (neg2 b57) b144 b143 b142
  have b177 : v 177 := u6x3 (d9833 v h) (neg2 b58) (neg2 b57) b179 b5 b178
  have b86 : v 86 := u2x1 h.g10.c923 (neg2 b177)
  have b11 : v 11 := u2x1 h.g10.c925 (neg2 b177)
  exact u10x10 (d17852 v h) (neg2 b11) (neg2 b101) (neg2 b79) (neg2 b29) (neg2 b93) (neg2 b86) b547 (neg2 b18) (neg2 b2) (neg2 b9)

theorem d18464 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 544 ∨ ¬ v 79 ∨ v 144 ∨ v 179 ∨ ¬ v 101 ∨ ¬ v 29 ∨ ¬ v 68 ∨ v 444 ∨ ¬ v 19 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b144 : ¬ v 144 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b17 : v 17 := u3x2 h.g7.c617 (neg2 b68) (neg2 b79)
  have b3 : ¬ v 3 := u4x0 h.g2.c170 (neg2 b6) (neg2 b17) (neg2 b19)
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b60 : ¬ v 60 := u3x1 h.g27.c2428 (neg2 b476) b26
  have b85 : v 85 := u12x0 (d18463 v h) b26 b78 (neg2 b79) b144 b179 (neg2 b101) (neg2 b29) (neg2 b68) b5 (neg2 b18) (neg2 b9)
  have b12 : v 12 := u6x1 (d15775 v h) b544 (neg2 b85) b3 (neg2 b58) b60
  have b323 : ¬ v 323 := u7x0 (d18341 v h) b4 b544 b60 (neg2 b85) b3 b543
  have b22 : ¬ v 22 := u4x3 h.g2.c184 (neg2 b6) (neg2 b12) (neg2 b19)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b287 : ¬ v 287 := u3x1 h.g23.c2058 (neg2 b374) b5
  have b546 : v 546 := u5x2 (d10476 v h) b3 (neg2 b275) b544 (neg2 b85)
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b353 : v 353 := u2x1 h.g31.c2735 (neg2 b546)
  exact u5x5 (d10347 v h) b22 (neg2 b353) b445 b443 b444

theorem d18465 (v : Nat → Prop) (h : Inputs v) : ¬ v 138 ∨ v 81 ∨ v 208 ∨ v 27 ∨ v 20 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 19 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inl z))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b339 : ¬ v 339 := u4x0 (d11567 v h) (neg2 b138) (neg2 b173) (neg2 b18)
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  have b87 : ¬ v 87 := u9x1 (d18217 v h) (neg2 b138) (neg2 b58) b443 b27 (neg2 b101) b5 b444 (neg2 b18)
  have b94 : ¬ v 94 := u5x0 (d13677 v h) (neg2 b19) (neg2 b138) (neg2 b18) (neg2 b173)
  have b218 : ¬ v 218 := u2x0 h.g12.c1079 (neg2 b92)
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b223 : ¬ v 223 := u2x0 h.g12.c1092 b94
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b16 : ¬ v 16 := u4x1 h.g2.c186 (neg2 b6) (neg2 b19) (neg2 b24)
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b8 : v 8 := u6x4 (d9860 v h) b80 (neg2 b72) b218 b219 b217
  have b252 : v 252 := u6x4 (d9884 v h) b81 (neg2 b72) b254 b10 b253
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b88 : v 88 := u2x1 h.g14.c1213 (neg2 b252)
  exact u11x11 (d6238 v h) (neg2 b88) (neg2 b102) b339 b291 b289 b337 b443 b35 b336 b288 b444

theorem d18466 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ v 35 ∨ ¬ v 137 ∨ ¬ v 102 ∨ v 289 ∨ v 337 ∨ v 443 ∨ v 444 ∨ ¬ v 19 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b173 : ¬ v 173 := u3x0 h.g10.c909 (neg2 b95) b35
  have b291 : ¬ v 291 := u3x0 h.g16.c1414 (neg2 b95) b35
  have b339 : ¬ v 339 := u3x0 h.g20.c1786 (neg2 b95) b35
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  exact u12x12 (d18417 v h) (neg2 b102) (neg2 b137) b35 b339 b291 (neg2 b19) (neg2 b172) b289 b337 b443 b444 (neg2 b18)

theorem d18467 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 137 ∨ ¬ v 26 ∨ v 608 ∨ v 612 ∨ v 81 ∨ ¬ v 63 ∨ ¬ v 79 ∨ ¬ v 102 ∨ ¬ v 101 ∨ ¬ v 29 ∨ v 27 ∨ v 20 ∨ v 289 ∨ v 337 ∨ v 607 ∨ v 555 ∨ v 443 ∨ v 444 ∨ ¬ v 19 ∨ ¬ v 18 ∨ ¬ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b607 : ¬ v 607 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b555 : ¬ v 555 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b366 : ¬ v 366 := u1x0 (d17302 v h) 
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b21 : ¬ v 21 := u4x1 h.g3.c318 (neg2 b18) (neg2 b26) (neg2 b29)
  have b95 : ¬ v 95 := u10x0 (d18466 v h) b35 (neg2 b137) (neg2 b102) b289 b337 b443 b444 (neg2 b19) (neg2 b18)
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b258 : ¬ v 258 := u2x0 h.g14.c1230 b95
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b24 : ¬ v 24 := u4x3 h.g2.c186 (neg2 b6) (neg2 b16) (neg2 b19)
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b367 : ¬ v 367 := u3x0 h.g22.c1997 (neg2 b79) b24
  have b319 : ¬ v 319 := u3x0 h.g18.c1625 (neg2 b79) b24
  have b257 : v 257 := u6x4 (d9889 v h) (neg2 b79) (neg2 b73) b259 b21 b258
  have b88 : v 88 := u2x1 h.g14.c1227 (neg2 b257)
  have b22 : v 22 := u2x1 h.g14.c1229 (neg2 b257)
  have b34 : v 34 := u3x2 h.g8.c764 (neg2 b137) (neg2 b88)
  have b172 : ¬ v 172 := u3x0 h.g10.c902 (neg2 b88) b35
  have b30 : ¬ v 30 := u4x3 h.g3.c319 (neg2 b18) (neg2 b22) (neg2 b26)
  have b37 : ¬ v 37 := u4x3 h.g5.c430 (neg2 b26) (neg2 b29) (neg2 b34)
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b556 : ¬ v 556 := u3x0 h.g32.c2847 (neg2 b63) b37
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b335 : ¬ v 335 := u10x0 (d12129 v h) b608 b556 b607 b35 b555 (neg2 b88) b30 b27 (neg2 b101)
  have b369 : ¬ v 369 := u3x0 h.g22.c2011 (neg2 b93) b24
  have b32 : v 32 := u7x3 (d18035 v h) b24 b319 b367 b20 (neg2 b102) (neg2 b93)
  have b445 : v 445 := u4x1 (d10342 v h) b335 b443 b444
  have b40 : ¬ v 40 := u4x3 h.g5.c433 (neg2 b26) (neg2 b32) (neg2 b34)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b365 : ¬ v 365 := u6x2 (d10118 v h) b40 (neg2 b88) b367 b366 b369
  have b614 : v 614 := u5x2 (d10273 v h) b35 (neg2 b287) b612 (neg2 b102)
  exact u2x2 h.g39.c3452 (neg2 b614) b365

theorem d18468 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 208 ∨ v 27 ∨ v 20 ∨ ¬ v 68 ∨ v 444 ∨ ¬ v 19 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b29 : v 29 := u4x2 (d16465 v h) b208 b207 (neg2 b75)
  have b100 : ¬ v 100 := u5x0 (d10322 v h) b20 b208 b207 b206
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b79 : v 79 := u10x0 (d18462 v h) b179 (neg2 b29) b208 b27 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b17 : v 17 := u3x2 h.g7.c617 (neg2 b68) (neg2 b79)
  have b3 : ¬ v 3 := u4x0 h.g2.c170 (neg2 b6) (neg2 b17) (neg2 b19)
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b61 : ¬ v 61 := u3x1 h.g27.c2429 (neg2 b476) b27
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b555 : ¬ v 555 := u2x0 h.g32.c2827 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b612 : ¬ v 612 := u3x0 (d13544 v h) (neg2 b508) (neg2 b476)
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b26 : v 26 := u14x0 (d18464 v h) b544 (neg2 b79) b144 b179 (neg2 b101) (neg2 b29) (neg2 b68) b444 (neg2 b19) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b138 : ¬ v 138 := u12x0 (d18465 v h) b81 b208 b27 b20 (neg2 b58) b444 (neg2 b19) b5 (neg2 b18) (neg2 b6) b10
  have b137 : v 137 := u4x1 (d10378 v h) (neg2 b62) b136 b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b35 : v 35 := u23x0 (d18467 v h) (neg2 b137) (neg2 b26) b608 b612 b81 (neg2 b63) (neg2 b79) (neg2 b102) (neg2 b101) (neg2 b29) b27 b20 b289 b337 b607 b555 b443 b444 (neg2 b19) (neg2 b18) (neg2 b6) b10
  have b8 : ¬ v 8 := u4x1 h.g2.c238 (neg2 b6) (neg2 b35) (neg2 b36)
  have b34 : ¬ v 34 := u4x2 h.g4.c344 (neg2 b18) (neg2 b19) (neg2 b35)
  have b60 : ¬ v 60 := u3x1 h.g29.c2554 (neg2 b508) b34
  exact u14x14 (d18330 v h) b60 (neg2 b85) b8 (neg2 b19) b3 b61 b34 (neg2 b102) (neg2 b68) b59 b5 (neg2 b18) (neg2 b6) b10

theorem d18469 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 508 ∨ ¬ v 79 ∨ v 144 ∨ v 179 ∨ ¬ v 102 ∨ ¬ v 101 ∨ ¬ v 29 ∨ v 20 ∨ ¬ v 68 ∨ v 444 ∨ ¬ v 19 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b144 : ¬ v 144 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b17 : v 17 := u3x2 h.g7.c617 (neg2 b68) (neg2 b79)
  have b3 : ¬ v 3 := u4x0 h.g2.c170 (neg2 b6) (neg2 b17) (neg2 b19)
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b60 : ¬ v 60 := u3x1 h.g27.c2428 (neg2 b476) b26
  have b85 : v 85 := u12x0 (d18463 v h) b26 b78 (neg2 b79) b144 b179 (neg2 b101) (neg2 b29) (neg2 b68) b5 (neg2 b18) (neg2 b9)
  have b544 : v 544 := u14x1 (d18464 v h) b26 (neg2 b79) b144 b179 (neg2 b101) (neg2 b29) (neg2 b68) b444 (neg2 b19) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b8 : v 8 := u9x0 (d15039 v h) b10 (neg2 b379) b508 b4 (neg2 b62) b507 (neg2 b85) b60
  have b33 : v 33 := u6x5 (d15407 v h) b3 b508 (neg2 b58) b60 b10
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b30 : v 30 := u3x2 h.g28.c2431 (neg2 b476) (neg2 b64)
  have b11 : ¬ v 11 := u4x1 h.g0.c79 (neg2 b9) (neg2 b29) (neg2 b30)
  have b177 : ¬ v 177 := u2x0 h.g10.c925 b11
  have b178 : v 178 := u6x5 (d9833 v h) (neg2 b58) (neg2 b57) b179 b177 b5
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b93 : v 93 := u2x1 h.g10.c926 (neg2 b178)
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b153 : ¬ v 153 := u2x0 h.g9.c818 b31
  have b152 : v 152 := u6x4 (d9817 v h) b78 (neg2 b74) b154 b153 b26
  have b87 : ¬ v 87 := u2x1 h.g9.c814 (neg2 b152)
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b16 : ¬ v 16 := u4x1 h.g2.c186 (neg2 b6) (neg2 b19) (neg2 b24)
  have b40 : ¬ v 40 := u4x3 h.g4.c343 (neg2 b17) (neg2 b24) (neg2 b33)
  have b66 : ¬ v 66 := u3x1 h.g31.c2726 (neg2 b544) b16
  have b612 : v 612 := u8x3 (d4989 v h) (neg2 b102) b35 b40 b508 b443 (neg2 b377) b444
  exact u2x2 h.g39.c3435 (neg2 b612) b66

theorem d18470 (v : Nat → Prop) (h : Inputs v) : ¬ v 138 ∨ v 257 ∨ v 21 ∨ v 508 ∨ ¬ v 17 ∨ v 208 ∨ v 27 ∨ v 20 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 19 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b257 : ¬ v 257 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b33 : v 33 := u7x0 (d17801 v h) b5 b508 b444 b21 (neg2 b58) b443
  have b35 : ¬ v 35 := u4x3 h.g4.c338 (neg2 b17) (neg2 b19) (neg2 b33)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b339 : ¬ v 339 := u4x0 (d11567 v h) (neg2 b138) (neg2 b173) (neg2 b18)
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  have b81 : v 81 := u12x1 (d18465 v h) (neg2 b138) b208 b27 b20 (neg2 b58) b444 (neg2 b19) b5 (neg2 b18) (neg2 b6) b10
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b612 : ¬ v 612 := u2x0 h.g39.c3436 (neg2 b81)
  have b24 : v 24 := u16x0 (d14078 v h) (neg2 b73) b80 b27 b336 b288 b444 b291 b339 b21 b443 b20 b35 (neg2 b101) b257 (neg2 b93)
  have b40 : v 40 := u8x2 (d4989 v h) (neg2 b102) b35 b612 b508 b443 (neg2 b377) b444
  exact u4x4 h.g4.c343 (neg2 b17) (neg2 b24) (neg2 b33) (neg2 b40)

theorem d18471 (v : Nat → Prop) (h : Inputs v) : v 208 ∨ v 27 ∨ v 20 ∨ ¬ v 68 ∨ v 444 ∨ ¬ v 19 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : ¬ v 208 := fun z => rejected (Or.inl z)
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b29 : v 29 := u4x2 (d16465 v h) b208 b207 (neg2 b75)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b100 : ¬ v 100 := u5x0 (d10322 v h) b20 b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b79 : v 79 := u10x0 (d18462 v h) b179 (neg2 b29) b208 b27 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b17 : v 17 := u3x2 h.g7.c617 (neg2 b68) (neg2 b79)
  have b3 : ¬ v 3 := u4x0 h.g2.c170 (neg2 b6) (neg2 b17) (neg2 b19)
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b508 : ¬ v 508 := u11x0 (d18468 v h) b208 b27 b20 (neg2 b68) b444 (neg2 b19) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b26 : v 26 := u16x0 (d18469 v h) b508 (neg2 b79) b144 b179 (neg2 b102) (neg2 b101) (neg2 b29) b20 (neg2 b68) b444 (neg2 b19) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b21 : ¬ v 21 := u4x1 h.g3.c318 (neg2 b18) (neg2 b26) (neg2 b29)
  have b33 : v 33 := u7x0 (d17801 v h) b5 b508 b444 b21 (neg2 b58) b443
  have b35 : ¬ v 35 := u4x3 h.g4.c338 (neg2 b17) (neg2 b19) (neg2 b33)
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b88 : ¬ v 88 := u10x0 (d18354 v h) b136 b35 b34 (neg2 b102) b289 b337 b443 b444 (neg2 b18)
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b138 : ¬ v 138 := u15x0 (d18470 v h) b257 b21 b508 (neg2 b17) b208 b27 b20 (neg2 b58) b444 (neg2 b19) b5 (neg2 b18) (neg2 b6) b10
  have b137 : v 137 := u4x1 (d10378 v h) (neg2 b62) b136 b138
  have b95 : ¬ v 95 := u10x0 (d18466 v h) b35 (neg2 b137) (neg2 b102) b289 b337 b443 b444 (neg2 b19) (neg2 b18)
  have b258 : ¬ v 258 := u2x0 h.g14.c1230 b95
  have b259 : v 259 := u6x2 (d9889 v h) (neg2 b79) (neg2 b73) b21 b257 b258
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b32 : ¬ v 32 := u4x3 h.g3.c321 (neg2 b18) (neg2 b24) (neg2 b26)
  have b40 : ¬ v 40 := u4x3 h.g4.c343 (neg2 b17) (neg2 b24) (neg2 b33)
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b612 : v 612 := u8x3 (d4989 v h) (neg2 b102) b35 b40 b508 b443 (neg2 b377) b444
  exact u2x2 h.g39.c3435 (neg2 b612) b66

theorem d18472 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ ¬ v 508 ∨ ¬ v 137 ∨ v 3 ∨ ¬ v 172 ∨ v 339 ∨ v 291 ∨ v 61 ∨ ¬ v 68 ∨ v 444 ∨ ¬ v 19 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b35 : v 35 := u12x2 (d18417 v h) (neg2 b102) (neg2 b137) b339 b291 (neg2 b19) (neg2 b172) b289 b337 b443 b444 (neg2 b18)
  have b8 : ¬ v 8 := u4x1 h.g2.c238 (neg2 b6) (neg2 b35) (neg2 b36)
  have b34 : ¬ v 34 := u4x2 h.g4.c344 (neg2 b18) (neg2 b19) (neg2 b35)
  have b60 : v 60 := u14x0 (d18330 v h) (neg2 b85) b8 (neg2 b19) b3 b61 b34 (neg2 b102) (neg2 b68) b59 b5 (neg2 b18) (neg2 b6) b10
  exact u3x3 h.g29.c2554 (neg2 b508) (neg2 b60) b34

theorem d18473 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 29 ∨ v 27 ∨ v 20 ∨ ¬ v 68 ∨ v 444 ∨ ¬ v 19 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b208 : v 208 := u10x0 (d18471 v h) b27 b20 (neg2 b68) b444 (neg2 b19) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b173 : ¬ v 173 := u5x4 (d7213 v h) (neg2 b476) b443 (neg2 b208) b444
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b79 : v 79 := u13x3 (d18440 v h) (neg2 b19) b20 (neg2 b208) (neg2 b68) b59 (neg2 b378) b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b17 : v 17 := u3x2 h.g7.c617 (neg2 b68) (neg2 b79)
  have b3 : ¬ v 3 := u4x0 h.g2.c170 (neg2 b6) (neg2 b17) (neg2 b19)
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b137 : v 137 := u4x1 (d10378 v h) (neg2 b62) b136 b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b548 : ¬ v 548 := u3x0 h.g32.c2764 (neg2 b62) b20
  have b252 : ¬ v 252 := u10x0 (d18434 v h) (neg2 b19) b548 b173 b443 (neg2 b68) b59 b5 b444 (neg2 b6)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b339 : ¬ v 339 := u3x0 h.g20.c1785 (neg2 b94) b27
  have b291 : ¬ v 291 := u3x0 h.g16.c1413 (neg2 b94) b27
  have b61 : ¬ v 61 := u3x1 h.g27.c2429 (neg2 b476) b27
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b102 : ¬ v 102 := u15x0 (d18472 v h) (neg2 b508) (neg2 b137) b3 (neg2 b172) b339 b291 b61 (neg2 b68) b444 (neg2 b19) b5 (neg2 b18) (neg2 b6) b10
  have b254 : ¬ v 254 := u2x0 h.g14.c1219 b102
  have b21 : v 21 := u8x3 (d18436 v h) b81 b102 b252 (neg2 b19) b257 (neg2 b6) b10
  have b253 : v 253 := u6x5 (d9884 v h) b81 (neg2 b72) b254 b10 b252
  have b2 : ¬ v 2 := u4x0 h.g0.c38 (neg2 b9) (neg2 b18) (neg2 b21)
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b14 : v 14 := u2x1 h.g14.c1218 (neg2 b253)
  have b283 : ¬ v 283 := u3x0 h.g15.c1351 (neg2 b58) b2
  have b331 : ¬ v 331 := u3x0 h.g19.c1723 (neg2 b58) b2
  have b23 : ¬ v 23 := u4x3 h.g2.c185 (neg2 b6) (neg2 b14) (neg2 b19)
  have b101 : ¬ v 101 := u8x3 (d18108 v h) b26 b4 (neg2 b94) (neg2 b85) b331 b283 b411
  have b223 : ¬ v 223 := u2x0 h.g12.c1094 b23
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  exact u6x6 (d9864 v h) b80 (neg2 b73) b224 b223 b20 b222

theorem d18474 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ v 508 ∨ ¬ v 85 ∨ ¬ v 17 ∨ ¬ v 58 ∨ ¬ v 19 ∨ ¬ v 18 ∨ ¬ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b8 : ¬ v 8 := u4x1 h.g2.c238 (neg2 b6) (neg2 b35) (neg2 b36)
  have b34 : ¬ v 34 := u4x2 h.g4.c344 (neg2 b18) (neg2 b19) (neg2 b35)
  have b33 : ¬ v 33 := u4x2 h.g4.c338 (neg2 b17) (neg2 b19) (neg2 b35)
  have b63 : ¬ v 63 := u10x1 (d13573 v h) b411 b508 b8 b10 (neg2 b62) b543 b507 b4 (neg2 b85)
  have b299 : ¬ v 299 := u7x4 (d11693 v h) (neg2 b62) (neg2 b379) b10 b8 b4 (neg2 b85)
  exact u7x7 (d13734 v h) b299 b33 b34 b63 (neg2 b18) (neg2 b17) (neg2 b376)

theorem d18475 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ ¬ v 137 ∨ ¬ v 172 ∨ v 339 ∨ v 291 ∨ v 27 ∨ v 289 ∨ v 337 ∨ v 443 ∨ v 444 ∨ ¬ v 19 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  exact u12x12 (d18414 v h) (neg2 b137) b292 b340 b339 b291 (neg2 b19) (neg2 b172) b289 b337 b443 b444 (neg2 b18)

theorem d18476 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 27 ∨ v 20 ∨ ¬ v 68 ∨ v 444 ∨ ¬ v 19 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b208 : v 208 := u10x0 (d18471 v h) b27 b20 (neg2 b68) b444 (neg2 b19) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b173 : ¬ v 173 := u5x4 (d7213 v h) (neg2 b476) b443 (neg2 b208) b444
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b548 : ¬ v 548 := u3x0 h.g32.c2764 (neg2 b62) b20
  have b252 : ¬ v 252 := u10x0 (d18434 v h) (neg2 b19) b548 b173 b443 (neg2 b68) b59 b5 b444 (neg2 b6)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b339 : ¬ v 339 := u3x0 h.g20.c1785 (neg2 b94) b27
  have b291 : ¬ v 291 := u3x0 h.g16.c1413 (neg2 b94) b27
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b79 : v 79 := u13x3 (d18440 v h) (neg2 b19) b20 (neg2 b208) (neg2 b68) b59 (neg2 b378) b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b17 : v 17 := u3x2 h.g7.c617 (neg2 b68) (neg2 b79)
  have b3 : ¬ v 3 := u4x0 h.g2.c170 (neg2 b6) (neg2 b17) (neg2 b19)
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b137 : v 137 := u4x1 (d10378 v h) (neg2 b62) b136 b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b508 : ¬ v 508 := u11x0 (d18473 v h) (neg2 b29) b27 b20 (neg2 b68) b444 (neg2 b19) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b35 : ¬ v 35 := u9x0 (d18474 v h) b508 (neg2 b85) (neg2 b17) (neg2 b58) (neg2 b19) (neg2 b18) (neg2 b6) b10
  have b102 : ¬ v 102 := u12x0 (d18417 v h) (neg2 b137) b35 b339 b291 (neg2 b19) (neg2 b172) b289 b337 b443 b444 (neg2 b18)
  have b254 : ¬ v 254 := u2x0 h.g14.c1219 b102
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b101 : ¬ v 101 := u12x0 (d18475 v h) (neg2 b137) (neg2 b172) b339 b291 b27 b289 b337 b443 b444 (neg2 b19) (neg2 b18)
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b223 : v 223 := u6x3 (d9864 v h) b80 (neg2 b73) b224 b20 b222
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  have b14 : ¬ v 14 := u4x1 h.g2.c185 (neg2 b6) (neg2 b19) (neg2 b23)
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b81 : v 81 := u6x0 (d9884 v h) (neg2 b72) b254 b10 b252 b253
  have b584 : ¬ v 584 := u2x0 h.g36.c3139 (neg2 b81)
  have b33 : v 33 := u3x2 h.g7.c619 (neg2 b68) (neg2 b81)
  have b39 : v 39 := u8x0 (d18419 v h) b584 (neg2 b95) b35 b508 (neg2 b58) b443 b444
  exact u4x4 h.g4.c342 (neg2 b17) (neg2 b23) (neg2 b33) (neg2 b39)

theorem d18477 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 20 ∨ ¬ v 68 ∨ v 444 ∨ ¬ v 19 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b208 : v 208 := u10x0 (d18471 v h) b27 b20 (neg2 b68) b444 (neg2 b19) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b173 : ¬ v 173 := u5x4 (d7213 v h) (neg2 b476) b443 (neg2 b208) b444
  have b291 : ¬ v 291 := u3x0 h.g16.c1413 (neg2 b94) b27
  have b339 : ¬ v 339 := u3x0 h.g20.c1785 (neg2 b94) b27
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b29 : ¬ v 29 := u10x0 (d18476 v h) b27 b20 (neg2 b68) b444 (neg2 b19) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b63 : ¬ v 63 := u3x1 h.g27.c2430 (neg2 b476) b29
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b101 : ¬ v 101 := u4x1 (d14810 v h) b29 (neg2 b94) b242
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b223 : v 223 := u6x3 (d9864 v h) b80 (neg2 b73) b224 b20 b222
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  have b14 : ¬ v 14 := u4x1 h.g2.c185 (neg2 b6) (neg2 b19) (neg2 b23)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b8 : v 8 := u6x4 (d9860 v h) b80 (neg2 b72) b218 b219 b217
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b137 : v 137 := u10x0 (d18416 v h) (neg2 b8) b508 b138 b443 (neg2 b68) b5 b444 (neg2 b18) (neg2 b9)
  exact u12x12 (d18417 v h) (neg2 b102) (neg2 b137) b35 b339 b291 (neg2 b19) (neg2 b172) b289 b337 b443 b444 (neg2 b18)

theorem d18478 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ v 208 ∨ v 20 ∨ ¬ v 68 ∨ v 444 ∨ ¬ v 19 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b100 : ¬ v 100 := u5x0 (d10322 v h) b20 b208 b207 b206
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x2 (d16465 v h) b208 b207 (neg2 b75)
  have b27 : v 27 := u9x0 (d18477 v h) b20 (neg2 b68) b444 (neg2 b19) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b85 : v 85 := u14x0 (d18280 v h) (neg2 b27) b20 b208 b79 b443 (neg2 b68) b59 b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b31 : ¬ v 31 := u14x0 (d18290 v h) (neg2 b27) b20 b208 b79 b443 (neg2 b68) b59 b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b3 : v 3 := u14x0 (d18299 v h) (neg2 b27) b20 b208 b79 b443 (neg2 b68) b59 b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b78 : v 78 := u14x0 (d18310 v h) (neg2 b27) b20 b208 b79 b443 (neg2 b68) b59 b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  exact u18x18 (d18314 v h) (neg2 b19) (neg2 b78) (neg2 b3) b31 (neg2 b85) (neg2 b27) b179 b20 b243 (neg2 b101) b79 (neg2 b58) b59 b5 (neg2 b29) (neg2 b18) (neg2 b6) (neg2 b9)

theorem d18479 (v : Nat → Prop) (h : Inputs v) : v 208 ∨ v 20 ∨ ¬ v 68 ∨ v 444 ∨ ¬ v 19 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : ¬ v 208 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b27 : v 27 := u9x0 (d18477 v h) b20 (neg2 b68) b444 (neg2 b19) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b26 : ¬ v 26 := u4x2 h.g3.c316 (neg2 b18) (neg2 b19) (neg2 b27)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b29 : v 29 := u4x2 (d16465 v h) b208 b207 (neg2 b75)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b100 : ¬ v 100 := u5x0 (d10322 v h) b20 b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b79 : v 79 := u10x0 (d18478 v h) b208 b20 (neg2 b68) b444 (neg2 b19) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b544 : v 544 := u14x1 (d18464 v h) b26 (neg2 b79) b144 b179 (neg2 b101) (neg2 b29) (neg2 b68) b444 (neg2 b19) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b508 : v 508 := u16x1 (d18469 v h) b26 (neg2 b79) b144 b179 (neg2 b102) (neg2 b101) (neg2 b29) b20 (neg2 b68) b444 (neg2 b19) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b63 : ¬ v 63 := u3x1 h.g31.c2724 (neg2 b544) b10
  exact u2x2 h.g29.c2551 (neg2 b508) b63

theorem d18480 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 85 ∨ v 3 ∨ ¬ v 29 ∨ v 222 ∨ v 252 ∨ v 153 ∨ v 26 ∨ ¬ v 27 ∨ v 20 ∨ ¬ v 68 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b154 : v 154 := u8x1 (d18422 v h) b3 b544 b26 (neg2 b27) b153 (neg2 b68) (neg2 b6)
  have b14 : ¬ v 14 := u16x2 (d18450 v h) b26 b3 b544 (neg2 b85) (neg2 b27) b20 b222 b153 (neg2 b68) b59 b5 (neg2 b29) (neg2 b18) (neg2 b6) (neg2 b9)
  have b99 : v 99 := u2x1 h.g9.c819 (neg2 b154)
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b254 : ¬ v 254 := u2x0 h.g14.c1220 (neg2 b99)
  exact u6x6 (d9884 v h) b81 (neg2 b72) b254 b10 b252 b253

theorem d18481 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 20 ∨ ¬ v 68 ∨ v 444 ∨ ¬ v 19 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b208 : v 208 := u9x0 (d18479 v h) b20 (neg2 b68) b444 (neg2 b19) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b173 : ¬ v 173 := u5x4 (d7213 v h) (neg2 b476) b443 (neg2 b208) b444
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b548 : ¬ v 548 := u3x0 h.g32.c2764 (neg2 b62) b20
  have b252 : ¬ v 252 := u10x0 (d18434 v h) (neg2 b19) b548 b173 b443 (neg2 b68) b59 b5 b444 (neg2 b6)
  have b27 : v 27 := u9x0 (d18477 v h) b20 (neg2 b68) b444 (neg2 b19) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b26 : ¬ v 26 := u4x2 h.g3.c316 (neg2 b18) (neg2 b19) (neg2 b27)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b138 : ¬ v 138 := u3x0 h.g9.c770 (neg2 b94) b26
  have b153 : ¬ v 153 := u2x0 h.g9.c817 (neg2 b94)
  have b60 : ¬ v 60 := u3x1 h.g27.c2428 (neg2 b476) b26
  have b382 : v 382 := u2x0 h.g37.c3248 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b79 : v 79 := u13x3 (d18440 v h) (neg2 b19) b20 (neg2 b208) (neg2 b68) b59 (neg2 b378) b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b21 : ¬ v 21 := u4x1 h.g3.c323 (neg2 b19) (neg2 b27) (neg2 b29)
  have b17 : v 17 := u3x2 h.g7.c617 (neg2 b68) (neg2 b79)
  have b3 : ¬ v 3 := u4x0 h.g2.c170 (neg2 b6) (neg2 b17) (neg2 b19)
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b137 : v 137 := u4x1 (d10378 v h) (neg2 b62) b136 b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b508 : ¬ v 508 := u15x0 (d18480 v h) (neg2 b85) b3 (neg2 b29) b222 b252 b153 b26 (neg2 b27) b20 (neg2 b68) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b33 : v 33 := u6x5 (d15407 v h) b3 b508 (neg2 b58) b60 b10
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b433 : ¬ v 433 := u8x0 (d17839 v h) b34 (neg2 b86) b508 b548 b21 b547 b507
  have b434 : ¬ v 434 := u8x0 (d17927 v h) (neg2 b86) b508 b34 b548 b547 b507 b21
  have b12 : v 12 := u5x2 (d9916 v h) b60 (neg2 b380) b434 b433
  have b30 : ¬ v 30 := u4x3 h.g2.c212 (neg2 b6) (neg2 b12) (neg2 b27)
  have b152 : ¬ v 152 := u2x0 h.g9.c815 b30
  have b64 : ¬ v 64 := u3x1 h.g28.c2431 (neg2 b476) b30
  have b154 : v 154 := u6x2 (d9817 v h) b78 (neg2 b74) b153 b152 b26
  have b544 : ¬ v 544 := u2x0 h.g31.c2718 b64
  have b32 : v 32 := u2x1 h.g9.c821 (neg2 b154)
  have b323 : ¬ v 323 := u7x0 (d18341 v h) b4 b544 b60 (neg2 b85) b3 b543
  have b15 : ¬ v 15 := u4x1 h.g0.c81 (neg2 b9) (neg2 b29) (neg2 b32)
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b410 : ¬ v 410 := u2x0 h.g24.c2145 b323
  have b389 : v 389 := u5x4 (d9716 v h) b59 (neg2 b377) b390 b5
  have b409 : v 409 := u5x2 (d9726 v h) b59 (neg2 b382) b410 b15
  have b43 : v 43 := u2x1 h.g23.c2089 (neg2 b389)
  have b48 : v 48 := u2x1 h.g24.c2144 (neg2 b409)
  exact u4x4 h.g5.c466 (neg2 b27) (neg2 b32) (neg2 b43) (neg2 b48)

theorem d18482 (v : Nat → Prop) (h : Inputs v) : v 137 ∨ v 79 ∨ v 218 ∨ v 194 ∨ v 219 ∨ v 508 ∨ v 193 ∨ v 138 ∨ ¬ v 68 ∨ v 444 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b137 : ¬ v 137 := fun z => rejected (Or.inl z)
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b219 : ¬ v 219 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  have b2 : v 2 := u4x0 (d15548 v h) b137 (neg2 b58) b138
  have b8 : ¬ v 8 := u10x1 (d18416 v h) b137 b508 b138 b443 (neg2 b68) b5 b444 (neg2 b18) (neg2 b9)
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b217 : v 217 := u6x5 (d9860 v h) b80 (neg2 b72) b218 b219 b8
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b33 : v 33 := u7x0 (d17801 v h) b5 b508 b444 b21 (neg2 b58) b443
  have b12 : v 12 := u2x1 h.g12.c1077 (neg2 b217)
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b38 : ¬ v 38 := u4x3 h.g2.c229 (neg2 b3) (neg2 b12) (neg2 b33)
  have b192 : v 192 := u6x5 (d9844 v h) b79 (neg2 b75) b193 b194 b35
  exact u2x2 h.g11.c967 (neg2 b192) b38

theorem d18483 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ ¬ v 81 ∨ ¬ v 85 ∨ v 580 ∨ v 14 ∨ ¬ v 102 ∨ ¬ v 94 ∨ v 579 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b361 : ¬ v 361 := u3x0 h.g22.c1953 (neg2 b81) b39
  have b313 : ¬ v 313 := u3x0 h.g18.c1581 (neg2 b81) b39
  exact u9x9 (d17912 v h) b39 (neg2 b102) b361 b313 b580 (neg2 b85) b14 (neg2 b94) b579

theorem d18484 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ v 580 ∨ v 14 ∨ ¬ v 23 ∨ v 29 ∨ v 193 ∨ v 178 ∨ ¬ v 172 ∨ v 138 ∨ ¬ v 94 ∨ v 60 ∨ ¬ v 27 ∨ ¬ v 68 ∨ v 444 ∨ v 4 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inl z))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b178 : ¬ v 178 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b101 : ¬ v 101 := u4x1 (d14810 v h) b29 (neg2 b94) b242
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b63 : ¬ v 63 := u3x1 h.g27.c2430 (neg2 b476) b29
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b263 : ¬ v 263 := u2x0 h.g14.c1245 (neg2 b94)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b137 : v 137 := u14x0 (d18482 v h) b79 b218 b194 b219 b508 b193 b138 (neg2 b68) b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b8 : v 8 := u9x0 (d15039 v h) b10 (neg2 b379) b508 b4 (neg2 b62) b507 (neg2 b85) b60
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b192 : v 192 := u6x5 (d9844 v h) b79 (neg2 b75) b193 b194 b35
  have b81 : v 81 := u10x0 (d13779 v h) b29 (neg2 b27) b263 b88 b10 (neg2 b74) (neg2 b72) b253 (neg2 b6)
  have b38 : v 38 := u2x1 h.g11.c967 (neg2 b192)
  have b612 : ¬ v 612 := u2x0 h.g39.c3436 (neg2 b81)
  have b39 : v 39 := u8x0 (d18483 v h) (neg2 b81) (neg2 b85) b580 b14 (neg2 b102) (neg2 b94) b579
  have b34 : ¬ v 34 := u4x2 h.g4.c348 (neg2 b18) (neg2 b23) (neg2 b39)
  have b37 : v 37 := u10x5 (d14012 v h) (neg2 b102) (neg2 b379) b508 b612 b34 b10 b411 b507 b60
  have b7 : ¬ v 7 := u4x0 h.g1.c103 (neg2 b9) (neg2 b36) (neg2 b37)
  have b21 : ¬ v 21 := u4x0 h.g4.c360 (neg2 b23) (neg2 b37) (neg2 b39)
  have b11 : ¬ v 11 := u4x1 h.g1.c107 (neg2 b9) (neg2 b37) (neg2 b38)
  exact u8x8 (d17928 v h) b11 b5 b214 b178 b29 b7 (neg2 b58) b21

theorem d18485 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 68 ∨ v 444 ∨ ¬ v 19 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b27 : v 27 := u9x0 (d18477 v h) b20 (neg2 b68) b444 (neg2 b19) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b26 : ¬ v 26 := u4x2 h.g3.c316 (neg2 b18) (neg2 b19) (neg2 b27)
  have b60 : ¬ v 60 := u3x1 h.g27.c2428 (neg2 b476) b26
  have b208 : v 208 := u9x0 (d18479 v h) b20 (neg2 b68) b444 (neg2 b19) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b173 : ¬ v 173 := u5x4 (d7213 v h) (neg2 b476) b443 (neg2 b208) b444
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b153 : ¬ v 153 := u2x0 h.g9.c817 (neg2 b94)
  have b263 : ¬ v 263 := u2x0 h.g14.c1245 (neg2 b94)
  have b138 : ¬ v 138 := u3x0 h.g9.c770 (neg2 b94) b26
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b193 : ¬ v 193 := u2x0 h.g11.c968 b93
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b29 : ¬ v 29 := u9x0 (d18481 v h) b20 (neg2 b68) b444 (neg2 b19) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b63 : ¬ v 63 := u3x1 h.g27.c2430 (neg2 b476) b29
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b101 : ¬ v 101 := u4x1 (d14810 v h) b29 (neg2 b94) b242
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b154 : ¬ v 154 := u2x0 h.g9.c819 b99
  have b223 : v 223 := u6x3 (d9864 v h) b80 (neg2 b73) b224 b20 b222
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  have b31 : ¬ v 31 := u4x3 h.g3.c325 (neg2 b19) (neg2 b23) (neg2 b27)
  have b14 : ¬ v 14 := u4x1 h.g2.c185 (neg2 b6) (neg2 b19) (neg2 b23)
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b79 : v 79 := u19x0 (d18484 v h) b580 b14 (neg2 b23) b29 b193 b178 (neg2 b172) b138 (neg2 b94) b60 (neg2 b27) (neg2 b68) b444 b4 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b17 : v 17 := u3x2 h.g7.c617 (neg2 b68) (neg2 b79)
  have b3 : ¬ v 3 := u4x0 h.g2.c170 (neg2 b6) (neg2 b17) (neg2 b19)
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b33 : v 33 := u6x5 (d15407 v h) b3 b508 (neg2 b58) b60 b10
  have b152 : v 152 := u6x4 (d9817 v h) b78 (neg2 b74) b154 b153 b26
  have b35 : ¬ v 35 := u4x3 h.g4.c338 (neg2 b17) (neg2 b19) (neg2 b33)
  have b39 : ¬ v 39 := u4x3 h.g4.c342 (neg2 b17) (neg2 b23) (neg2 b33)
  have b85 : v 85 := u2x1 h.g9.c813 (neg2 b152)
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b81 : ¬ v 81 := u8x1 (d18483 v h) b39 (neg2 b85) b580 b14 (neg2 b102) (neg2 b94) b579
  exact u10x10 (d13779 v h) b81 b29 (neg2 b27) b263 b88 b10 (neg2 b74) (neg2 b72) b253 (neg2 b6)

theorem d18486 (v : Nat → Prop) (h : Inputs v) : v 208 ∨ ¬ v 68 ∨ v 444 ∨ ¬ v 19 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : ¬ v 208 := fun z => rejected (Or.inl z)
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b20 : v 20 := u8x0 (d18485 v h) (neg2 b68) b444 (neg2 b19) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b8 : ¬ v 8 := u4x1 h.g2.c182 (neg2 b6) (neg2 b19) (neg2 b20)
  have b35 : ¬ v 35 := u4x2 h.g4.c350 (neg2 b19) (neg2 b20) (neg2 b36)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b29 : v 29 := u4x2 (d16465 v h) b208 b207 (neg2 b75)
  have b79 : v 79 := u13x3 (d18375 v h) (neg2 b19) (neg2 b20) b208 (neg2 b68) b59 (neg2 b378) b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b17 : v 17 := u3x2 h.g7.c617 (neg2 b68) (neg2 b79)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b3 : ¬ v 3 := u4x0 h.g2.c170 (neg2 b6) (neg2 b17) (neg2 b19)
  have b27 : v 27 := u16x2 (d18331 v h) (neg2 b19) b3 (neg2 b20) b144 (neg2 b102) (neg2 b101) (neg2 b68) b59 (neg2 b378) b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  exact u16x16 (d18363 v h) b3 b8 b35 (neg2 b19) (neg2 b27) b34 b208 b443 (neg2 b68) b59 b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)

theorem d18487 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 339 ∨ v 291 ∨ v 61 ∨ ¬ v 172 ∨ v 138 ∨ ¬ v 20 ∨ ¬ v 68 ∨ v 444 ∨ ¬ v 19 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inl z))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b35 : ¬ v 35 := u4x2 h.g4.c350 (neg2 b19) (neg2 b20) (neg2 b36)
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b612 : ¬ v 612 := u3x0 (d13544 v h) (neg2 b508) (neg2 b476)
  have b21 : ¬ v 21 := u6x1 (d18360 v h) (neg2 b508) (neg2 b20) (neg2 b68) b444 (neg2 b18)
  have b102 : v 102 := u8x1 (d18436 v h) b81 b252 b21 (neg2 b19) b257 (neg2 b6) b10
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b137 : ¬ v 137 := u12x1 (d18417 v h) (neg2 b102) b35 b339 b291 (neg2 b19) (neg2 b172) b289 b337 b443 b444 (neg2 b18)
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b17 : ¬ v 17 := u4x2 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b19)
  have b287 : v 287 := u11x0 (d18409 v h) b340 b17 (neg2 b3) b339 b61 (neg2 b172) b337 b443 b444 (neg2 b6)
  have b374 : ¬ v 374 := u3x0 h.g23.c2058 (neg2 b287) b5
  have b614 : v 614 := u5x2 (d10273 v h) b35 (neg2 b287) b612 (neg2 b102)
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b329 : ¬ v 329 := u3x1 h.g39.c3454 (neg2 b614) b34
  have b414 : v 414 := u5x0 (d10499 v h) b411 (neg2 b68) (neg2 b136) (neg2 b375)
  exact u2x2 h.g24.c2190 (neg2 b414) b329

theorem d18488 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ v 508 ∨ v 339 ∨ v 291 ∨ v 61 ∨ ¬ v 172 ∨ v 138 ∨ v 35 ∨ ¬ v 68 ∨ v 444 ∨ ¬ v 19 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inl z))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b137 : ¬ v 137 := u12x1 (d18417 v h) (neg2 b102) b35 b339 b291 (neg2 b19) (neg2 b172) b289 b337 b443 b444 (neg2 b18)
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b17 : ¬ v 17 := u4x2 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b19)
  have b287 : v 287 := u11x0 (d18409 v h) b340 b17 (neg2 b3) b339 b61 (neg2 b172) b337 b443 b444 (neg2 b6)
  have b374 : ¬ v 374 := u3x0 h.g23.c2058 (neg2 b287) b5
  have b509 : ¬ v 509 := u3x0 h.g29.c2563 (neg2 b287) b35
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b414 : v 414 := u5x0 (d10499 v h) b411 (neg2 b68) (neg2 b136) (neg2 b375)
  exact u3x3 h.g25.c2194 (neg2 b414) (neg2 b347) b10

theorem d18489 (v : Nat → Prop) (h : Inputs v) : v 137 ∨ v 102 ∨ v 252 ∨ v 257 ∨ v 138 ∨ v 34 ∨ ¬ v 68 ∨ ¬ v 19 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b137 : ¬ v 137 := fun z => rejected (Or.inl z)
  have b102 : ¬ v 102 := fun z => rejected (Or.inr (Or.inl z))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b257 : ¬ v 257 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  have b2 : v 2 := u4x0 (d15548 v h) b137 (neg2 b58) b138
  have b81 : ¬ v 81 := u3x1 h.g8.c757 (neg2 b136) b34
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  exact u8x8 (d18436 v h) b81 b102 b252 b21 (neg2 b19) b257 (neg2 b6) b10

theorem d18490 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 68 ∨ v 444 ∨ ¬ v 19 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b20 : v 20 := u8x0 (d18485 v h) (neg2 b68) b444 (neg2 b19) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b35 : ¬ v 35 := u4x2 h.g4.c350 (neg2 b19) (neg2 b20) (neg2 b36)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b208 : v 208 := u8x0 (d18486 v h) (neg2 b68) b444 (neg2 b19) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b173 : ¬ v 173 := u5x4 (d7213 v h) (neg2 b476) b443 (neg2 b208) b444
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b8 : ¬ v 8 := u4x1 h.g2.c182 (neg2 b6) (neg2 b19) (neg2 b20)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b61 : ¬ v 61 := u3x1 h.g27.c2429 (neg2 b476) b27
  have b291 : ¬ v 291 := u3x0 h.g16.c1413 (neg2 b94) b27
  have b339 : ¬ v 339 := u3x0 h.g20.c1785 (neg2 b94) b27
  have b508 : ¬ v 508 := u14x0 (d18487 v h) b339 b291 b61 (neg2 b172) b138 (neg2 b20) (neg2 b68) b444 (neg2 b19) b5 (neg2 b18) (neg2 b6) b10
  have b102 : ¬ v 102 := u15x0 (d18488 v h) b508 b339 b291 b61 (neg2 b172) b138 b35 (neg2 b68) b444 (neg2 b19) b5 (neg2 b18) (neg2 b6) b10
  have b137 : v 137 := u11x0 (d18489 v h) b102 b252 b257 b138 b34 (neg2 b68) (neg2 b19) (neg2 b18) (neg2 b6) (neg2 b9)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b60 : v 60 := u9x8 (d15039 v h) b8 b10 (neg2 b379) b508 b4 (neg2 b62) b507 (neg2 b85)
  have b299 : ¬ v 299 := u7x4 (d11693 v h) (neg2 b62) (neg2 b379) b10 b8 b4 (neg2 b85)
  have b63 : ¬ v 63 := u10x1 (d13573 v h) b411 b508 b8 b10 (neg2 b62) b543 b507 b4 (neg2 b85)
  have b17 : v 17 := u10x2 (d16480 v h) (neg2 b19) b444 (neg2 b20) (neg2 b376) (neg2 b377) (neg2 b378) b59 (neg2 b60) (neg2 b18)
  have b33 : v 33 := u7x1 (d13734 v h) b299 b34 b63 (neg2 b18) (neg2 b17) (neg2 b376)
  exact u4x4 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b33) (neg2 b36)

theorem d18491 (v : Nat → Prop) (h : Inputs v) : v 137 ∨ v 194 ∨ v 548 ∨ v 576 ∨ ¬ v 86 ∨ v 138 ∨ ¬ v 20 ∨ ¬ v 68 ∨ v 444 ∨ ¬ v 19 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b137 : ¬ v 137 := fun z => rejected (Or.inl z)
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inl z))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b35 : ¬ v 35 := u4x2 h.g4.c350 (neg2 b19) (neg2 b20) (neg2 b36)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  have b2 : v 2 := u4x0 (d15548 v h) b137 (neg2 b58) b138
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b17 : ¬ v 17 := u4x2 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b19)
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b93 : ¬ v 93 := u11x1 (d18349 v h) b576 (neg2 b2) b17 (neg2 b20) (neg2 b58) b59 (neg2 b378) b5 b444 (neg2 b18)
  have b193 : ¬ v 193 := u2x0 h.g11.c968 b93
  have b192 : v 192 := u6x5 (d9844 v h) b79 (neg2 b75) b193 b194 b35
  have b38 : v 38 := u2x1 h.g11.c967 (neg2 b192)
  have b22 : ¬ v 22 := u4x1 h.g4.c356 (neg2 b20) (neg2 b36) (neg2 b38)
  have b390 : ¬ v 390 := u8x0 (d18433 v h) b17 b22 b548 (neg2 b86) b547 b443 b444
  have b389 : v 389 := u5x4 (d9716 v h) b59 (neg2 b377) b390 b5
  have b44 : ¬ v 44 := u8x4 (d17353 v h) (neg2 b19) b390 (neg2 b377) b59 (neg2 b18) (neg2 b2) (neg2 b20)
  have b275 : v 275 := u2x1 h.g23.c2087 (neg2 b389)
  have b393 : ¬ v 393 := u2x0 h.g23.c2100 b44
  have b323 : ¬ v 323 := u4x2 (d15634 v h) b17 (neg2 b275) b444
  have b394 : v 394 := u5x3 (d9718 v h) b59 (neg2 b378) b393 b7
  exact u2x2 h.g23.c2101 (neg2 b394) b323

theorem d18492 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 60 ∨ v 252 ∨ ¬ v 86 ∨ v 138 ∨ ¬ v 20 ∨ ¬ v 68 ∨ v 444 ∨ ¬ v 19 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inl z))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b8 : ¬ v 8 := u4x1 h.g2.c182 (neg2 b6) (neg2 b19) (neg2 b20)
  have b35 : ¬ v 35 := u4x2 h.g4.c350 (neg2 b19) (neg2 b20) (neg2 b36)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b612 : ¬ v 612 := u3x0 (d13544 v h) (neg2 b508) (neg2 b476)
  have b21 : ¬ v 21 := u6x1 (d18360 v h) (neg2 b508) (neg2 b20) (neg2 b68) b444 (neg2 b18)
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  have b102 : v 102 := u8x1 (d18436 v h) b81 b252 b21 (neg2 b19) b257 (neg2 b6) b10
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b137 : v 137 := u13x0 (d18491 v h) b194 b548 b576 (neg2 b86) b138 (neg2 b20) (neg2 b68) b444 (neg2 b19) b5 (neg2 b18) (neg2 b6)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b95 : ¬ v 95 := u10x0 (d18466 v h) b35 (neg2 b137) (neg2 b102) b289 b337 b443 b444 (neg2 b19) (neg2 b18)
  have b3 : v 3 := u14x4 (d18330 v h) b60 (neg2 b85) b8 (neg2 b19) b61 b34 (neg2 b102) (neg2 b68) b59 b5 (neg2 b18) (neg2 b6) b10
  have b16 : v 16 := u8x0 (d18329 v h) b612 (neg2 b85) b4 b8 b34 (neg2 b102) (neg2 b58)
  have b258 : ¬ v 258 := u2x0 h.g14.c1230 b95
  have b17 : ¬ v 17 := u4x2 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b19)
  have b24 : ¬ v 24 := u4x3 h.g2.c186 (neg2 b6) (neg2 b16) (neg2 b19)
  have b259 : v 259 := u9x1 (d18351 v h) (neg2 b508) b257 b258 b17 (neg2 b20) (neg2 b68) b444 (neg2 b18)
  exact u2x2 h.g14.c1235 (neg2 b259) b24

theorem d18493 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ v 444 ∨ ¬ v 19 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b20 : v 20 := u8x0 (d18485 v h) (neg2 b68) b444 (neg2 b19) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b35 : ¬ v 35 := u4x2 h.g4.c350 (neg2 b19) (neg2 b20) (neg2 b36)
  have b8 : ¬ v 8 := u4x1 h.g2.c182 (neg2 b6) (neg2 b19) (neg2 b20)
  have b208 : v 208 := u8x0 (d18486 v h) (neg2 b68) b444 (neg2 b19) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b173 : ¬ v 173 := u5x4 (d7213 v h) (neg2 b476) b443 (neg2 b208) b444
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b27 : v 27 := u8x0 (d18490 v h) (neg2 b68) b444 (neg2 b19) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b26 : ¬ v 26 := u4x2 h.g3.c316 (neg2 b18) (neg2 b19) (neg2 b27)
  have b60 : ¬ v 60 := u3x1 h.g27.c2428 (neg2 b476) b26
  have b508 : ¬ v 508 := u13x0 (d18492 v h) b60 b252 (neg2 b86) b138 (neg2 b20) (neg2 b68) b444 (neg2 b19) b5 (neg2 b18) (neg2 b6) b10
  have b85 : ¬ v 85 := u9x7 (d15039 v h) b8 b10 (neg2 b379) b508 b4 (neg2 b62) b507 b60
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  have b2 : v 2 := u4x0 (d15548 v h) b137 (neg2 b58) b138
  have b102 : v 102 := u11x1 (d18489 v h) b137 b252 b257 b138 b34 (neg2 b68) (neg2 b19) (neg2 b18) (neg2 b6) (neg2 b9)
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b81 : ¬ v 81 := u3x1 h.g8.c757 (neg2 b136) b34
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b24 : ¬ v 24 := u9x0 (d18372 v h) b508 (neg2 b19) (neg2 b27) (neg2 b20) (neg2 b102) (neg2 b377) b443 b444
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b33 : v 33 := u7x0 (d17801 v h) b5 b508 b444 b21 (neg2 b58) b443
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b79 : ¬ v 79 := u8x0 (d17880 v h) b508 (neg2 b3) (neg2 b86) (neg2 b6) b444 (neg2 b68) b21
  have b254 : v 254 := u15x0 (d18374 v h) b259 b81 (neg2 b78) b21 b35 (neg2 b19) (neg2 b102) b79 b289 b337 b443 b444 (neg2 b6) b10
  have b258 : v 258 := u6x5 (d9888 v h) b81 (neg2 b73) b259 b21 b257
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b95 : v 95 := u2x1 h.g14.c1230 (neg2 b258)
  have b40 : ¬ v 40 := u4x3 h.g2.c231 (neg2 b3) (neg2 b16) (neg2 b33)
  have b291 : ¬ v 291 := u3x0 h.g16.c1414 (neg2 b95) b35
  have b339 : ¬ v 339 := u3x0 h.g20.c1786 (neg2 b95) b35
  have b61 : ¬ v 61 := u6x0 (d5257 v h) b444 (neg2 b102) (neg2 b78) b35 b40
  exact u15x15 (d18488 v h) (neg2 b102) b508 b339 b291 b61 (neg2 b172) b138 b35 (neg2 b68) b444 (neg2 b19) b5 (neg2 b18) (neg2 b6) b10

theorem d18494 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ v 27 ∨ v 20 ∨ ¬ v 69 ∨ v 444 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b79 : v 79 := u7x0 (d18188 v h) b179 b27 b5 b208 (neg2 b69) (neg2 b9)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b178 : v 178 := u6x5 (d9833 v h) (neg2 b58) (neg2 b57) b179 b177 b5
  have b13 : ¬ v 13 := u10x1 (d18184 v h) (neg2 b18) b27 b5 b20 (neg2 b79) (neg2 b58) b444 (neg2 b69) (neg2 b9)
  exact u2x2 h.g10.c928 (neg2 b178) b13

theorem d18495 (v : Nat → Prop) (h : Inputs v) : v 24 ∨ v 612 ∨ ¬ v 79 ∨ v 20 ∨ ¬ v 29 ∨ ¬ v 102 ∨ ¬ v 93 ∨ ¬ v 84 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : ¬ v 24 := fun z => rejected (Or.inl z)
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b318 : ¬ v 318 := u1x0 (d17292 v h) 
  have b366 : ¬ v 366 := u1x0 (d17302 v h) 
  have b321 : ¬ v 321 := u3x0 h.g18.c1639 (neg2 b93) b24
  have b369 : ¬ v 369 := u3x0 h.g22.c2011 (neg2 b93) b24
  have b367 : ¬ v 367 := u3x0 h.g22.c1997 (neg2 b79) b24
  have b319 : ¬ v 319 := u3x0 h.g18.c1625 (neg2 b79) b24
  have b32 : v 32 := u7x3 (d18035 v h) b24 b319 b367 b20 (neg2 b102) (neg2 b93)
  have b15 : ¬ v 15 := u4x1 h.g0.c81 (neg2 b9) (neg2 b29) (neg2 b32)
  have b317 : ¬ v 317 := u6x2 (d10059 v h) b15 (neg2 b84) b318 b319 b321
  have b365 : ¬ v 365 := u6x2 (d10115 v h) b15 (neg2 b84) b367 b366 b369
  have b614 : v 614 := u4x1 (d10271 v h) b317 b612 (neg2 b102)
  exact u2x2 h.g39.c3452 (neg2 b614) b365

theorem d18496 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ v 26 ∨ ¬ v 25 ∨ ¬ v 7 ∨ ¬ v 33 ∨ v 157 ∨ v 152 ∨ ¬ v 29 ∨ v 154 ∨ v 144 ∨ v 159 ∨ v 142 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b144 : ¬ v 144 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b142 : ¬ v 142 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b153 : v 153 := u6x3 (d9817 v h) b78 (neg2 b74) b154 b152 b26
  have b31 : v 31 := u2x1 h.g9.c818 (neg2 b153)
  have b13 : ¬ v 13 := u4x1 h.g0.c80 (neg2 b9) (neg2 b29) (neg2 b31)
  have b39 : ¬ v 39 := u4x3 h.g5.c426 (neg2 b25) (neg2 b31) (neg2 b33)
  have b143 : ¬ v 143 := u2x0 h.g9.c790 b13
  have b158 : ¬ v 158 := u2x0 h.g9.c832 b39
  have b2 : v 2 := u6x4 (d9808 v h) b78 (neg2 b57) b144 b143 b142
  have b34 : v 34 := u6x5 (d9820 v h) b78 (neg2 b75) b158 b159 b157
  exact u4x4 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b34) (neg2 b36)

theorem d18497 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ ¬ v 25 ∨ ¬ v 7 ∨ v 157 ∨ v 152 ∨ ¬ v 88 ∨ v 333 ∨ v 285 ∨ v 411 ∨ ¬ v 101 ∨ ¬ v 29 ∨ v 154 ∨ v 144 ∨ v 159 ∨ ¬ v 69 ∨ v 4 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b285 : ¬ v 285 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b144 : ¬ v 144 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b33 : v 33 := u3x2 h.g7.c626 (neg2 b69) (neg2 b88)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b78 : v 78 := u13x0 (d18496 v h) b26 (neg2 b25) (neg2 b7) (neg2 b33) b157 b152 (neg2 b29) b154 b144 b159 b142 (neg2 b9)
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b2 : v 2 := u10x3 (d14117 v h) b26 b331 b283 b333 b285 b411 (neg2 b101) (neg2 b62) (neg2 b69)
  have b34 : v 34 := u9x3 (d18432 v h) (neg2 b101) b283 b331 (neg2 b88) b333 b285 b26 b411
  exact u4x4 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b34) (neg2 b36)

theorem d18498 (v : Nat → Prop) (h : Inputs v) : ¬ v 138 ∨ v 254 ∨ v 81 ∨ ¬ v 377 ∨ ¬ v 79 ∨ v 208 ∨ ¬ v 69 ∨ v 4 ∨ ¬ v 19 ∨ v 5 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b254 : ¬ v 254 := fun z => rejected (Or.inr (Or.inl z))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b324 : ¬ v 324 := u1x0 (d17294 v h) 
  have b276 : ¬ v 276 := u1x0 (d17284 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b325 : ¬ v 325 := u3x0 h.g19.c1680 (neg2 b79) b17
  have b277 : ¬ v 277 := u3x0 h.g15.c1308 (neg2 b79) b17
  have b411 : ¬ v 411 := u2x0 h.g24.c2161 (neg2 b79)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x2 (d16465 v h) b208 b207 (neg2 b75)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b243 : ¬ v 243 := u3x0 (d11414 v h) (neg2 b19) (neg2 b173)
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b154 : ¬ v 154 := u2x0 h.g9.c819 b99
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b285 : ¬ v 285 := u3x0 (d12426 v h) (neg2 b138) (neg2 b173)
  have b333 : ¬ v 333 := u3x0 (d11516 v h) (neg2 b6) (neg2 b138)
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b252 : v 252 := u6x4 (d9884 v h) b81 (neg2 b72) b254 b10 b253
  have b85 : ¬ v 85 := u2x1 h.g14.c1214 (neg2 b252)
  have b12 : v 12 := u2x1 h.g14.c1215 (neg2 b252)
  have b88 : v 88 := u2x1 h.g14.c1213 (neg2 b252)
  have b152 : ¬ v 152 := u2x0 h.g9.c813 b85
  have b157 : ¬ v 157 := u2x0 h.g9.c827 b85
  have b22 : ¬ v 22 := u4x3 h.g2.c184 (neg2 b6) (neg2 b12) (neg2 b19)
  have b33 : v 33 := u3x2 h.g7.c626 (neg2 b69) (neg2 b88)
  have b112 : ¬ v 112 := u2x0 h.g7.c663 b22
  have b114 : v 114 := u6x2 (d9789 v h) (neg2 b79) (neg2 b73) b113 b17 b112
  have b98 : v 98 := u2x1 h.g7.c667 (neg2 b114)
  have b7 : v 7 := u5x1 (d10323 v h) (neg2 b98) b208 b207 b206
  have b1 : ¬ v 1 := u4x0 h.g1.c87 (neg2 b7) (neg2 b33) (neg2 b36)
  have b328 : ¬ v 328 := u3x0 h.g19.c1699 (neg2 b98) b1
  have b280 : ¬ v 280 := u3x0 h.g15.c1327 (neg2 b98) b1
  have b323 : ¬ v 323 := u7x6 (d10064 v h) (neg2 b84) b1 b328 b325 b324 b327
  have b275 : ¬ v 275 := u7x6 (d10008 v h) (neg2 b84) b1 b280 b277 b276 b279
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b59 : v 59 := u5x0 (d9716 v h) (neg2 b377) b390 b5 b389
  have b25 : v 25 := u3x2 h.g27.c2427 (neg2 b476) (neg2 b59)
  have b26 : v 26 := u17x0 (d18497 v h) (neg2 b25) (neg2 b7) b157 b152 (neg2 b88) b333 b285 b411 (neg2 b101) (neg2 b29) b154 b144 b159 (neg2 b69) b4 (neg2 b9)
  have b2 : ¬ v 2 := u4x0 h.g0.c66 (neg2 b9) (neg2 b26) (neg2 b29)
  have b34 : ¬ v 34 := u4x3 h.g5.c421 (neg2 b25) (neg2 b26) (neg2 b33)
  have b334 : ¬ v 334 := u3x0 h.g19.c1744 (neg2 b98) b2
  have b286 : ¬ v 286 := u3x0 h.g15.c1372 (neg2 b98) b2
  have b78 : v 78 := u11x0 (d13958 v h) (neg2 b75) (neg2 b57) b2 b34 (neg2 b7) b159 b144 (neg2 b36) b157 b142
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  exact u11x11 (d14354 v h) (neg2 b88) b331 b283 (neg2 b62) b334 b286 b34 b333 b285 b411 b60

theorem d18499 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 27 ∨ v 20 ∨ v 208 ∨ ¬ v 69 ∨ v 4 ∨ ¬ v 19 ∨ v 5 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b61 : ¬ v 61 := u3x1 h.g27.c2429 (neg2 b476) b27
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b79 : v 79 := u7x0 (d18188 v h) b179 b27 b5 b208 (neg2 b69) (neg2 b9)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b29 : v 29 := u4x2 (d16465 v h) b208 b207 (neg2 b75)
  have b243 : ¬ v 243 := u3x0 (d11414 v h) (neg2 b19) (neg2 b173)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b612 : ¬ v 612 := u3x0 (d13544 v h) (neg2 b508) (neg2 b476)
  have b24 : v 24 := u9x0 (d18495 v h) b612 (neg2 b79) b20 (neg2 b29) (neg2 b102) (neg2 b93) (neg2 b84) (neg2 b9)
  have b16 : ¬ v 16 := u4x1 h.g2.c186 (neg2 b6) (neg2 b19) (neg2 b24)
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b138 : ¬ v 138 := u12x0 (d18498 v h) b254 b81 (neg2 b377) (neg2 b79) b208 (neg2 b69) b4 (neg2 b19) b5 (neg2 b6) (neg2 b9)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b8 : v 8 := u6x4 (d9860 v h) b80 (neg2 b72) b218 b219 b217
  have b253 : v 253 := u6x5 (d9884 v h) b81 (neg2 b72) b254 b10 b252
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b95 : v 95 := u2x1 h.g14.c1216 (neg2 b253)
  exact u3x3 h.g10.c909 (neg2 b173) (neg2 b95) b35

theorem d18500 (v : Nat → Prop) (h : Inputs v) : v 24 ∨ v 213 ∨ ¬ v 79 ∨ v 20 ∨ ¬ v 101 ∨ ¬ v 29 ∨ ¬ v 102 ∨ ¬ v 93 ∨ ¬ v 84 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : ¬ v 24 := fun z => rejected (Or.inl z)
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b318 : ¬ v 318 := u1x0 (d17292 v h) 
  have b366 : ¬ v 366 := u1x0 (d17302 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b607 : ¬ v 607 := u2x0 h.g38.c3382 (neg2 b79)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b321 : ¬ v 321 := u3x0 h.g18.c1639 (neg2 b93) b24
  have b369 : ¬ v 369 := u3x0 h.g22.c2011 (neg2 b93) b24
  have b367 : ¬ v 367 := u3x0 h.g22.c1997 (neg2 b79) b24
  have b319 : ¬ v 319 := u3x0 h.g18.c1625 (neg2 b79) b24
  have b32 : v 32 := u7x3 (d18035 v h) b24 b319 b367 b20 (neg2 b102) (neg2 b93)
  have b15 : ¬ v 15 := u4x1 h.g0.c81 (neg2 b9) (neg2 b29) (neg2 b32)
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b317 : ¬ v 317 := u6x2 (d10059 v h) b15 (neg2 b84) b318 b319 b321
  have b365 : ¬ v 365 := u6x2 (d10115 v h) b15 (neg2 b84) b367 b366 b369
  have b7 : v 7 := u6x2 (d9856 v h) b80 (neg2 b57) b213 b212 b214
  have b610 : ¬ v 610 := u2x0 h.g38.c3411 b365
  have b28 : ¬ v 28 := u4x2 h.g0.c75 (neg2 b7) (neg2 b9) (neg2 b29)
  have b608 : v 608 := u5x2 (d10263 v h) b317 b610 (neg2 b101) b607
  exact u3x3 h.g38.c3399 (neg2 b608) (neg2 b62) b28

theorem d18501 (v : Nat → Prop) (h : Inputs v) : ¬ v 138 ∨ v 254 ∨ v 508 ∨ ¬ v 377 ∨ ¬ v 79 ∨ v 444 ∨ ¬ v 19 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b254 : ¬ v 254 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b379 : v 379 := u2x0 h.g29.c2530 (neg2 b79)
  have b411 : ¬ v 411 := u2x0 h.g24.c2161 (neg2 b79)
  have b70 : ¬ v 70 := u2x0 (d18220 v h) b5
  have b68 : ¬ v 68 := u7x0 (d18493 v h) b444 (neg2 b19) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b69 : v 69 := u4x2 (d10396 v h) (neg2 b62) b68 b70
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b507 : ¬ v 507 := u5x1 (d12046 v h) b475 b207 b206 b208
  have b243 : ¬ v 243 := u3x0 (d11414 v h) (neg2 b19) (neg2 b173)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b339 : ¬ v 339 := u4x0 (d11567 v h) (neg2 b138) (neg2 b173) (neg2 b18)
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  have b81 : v 81 := u12x2 (d18498 v h) (neg2 b138) b254 (neg2 b377) (neg2 b79) b208 (neg2 b69) b4 (neg2 b19) b5 (neg2 b6) (neg2 b9)
  have b612 : ¬ v 612 := u2x0 h.g39.c3436 (neg2 b81)
  have b35 : v 35 := u10x1 (d14132 v h) (neg2 b81) b339 b291 b443 (neg2 b102) b444 (neg2 b62) b5 (neg2 b84)
  have b34 : ¬ v 34 := u4x2 h.g4.c344 (neg2 b18) (neg2 b19) (neg2 b35)
  have b21 : v 21 := u11x4 (d14377 v h) (neg2 b79) (neg2 b19) b508 b575 b34 b507 (neg2 b138) b411 (neg2 b6) (neg2 b69)
  have b37 : v 37 := u10x5 (d14012 v h) (neg2 b102) (neg2 b379) b508 b612 b34 b10 b411 b507 b60
  exact u4x4 h.g4.c351 (neg2 b19) (neg2 b21) (neg2 b35) (neg2 b37)

theorem d18502 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 20 ∨ v 444 ∨ ¬ v 19 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b70 : ¬ v 70 := u2x0 (d18220 v h) b5
  have b68 : ¬ v 68 := u7x0 (d18493 v h) b444 (neg2 b19) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b69 : v 69 := u4x2 (d10396 v h) (neg2 b62) b68 b70
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b352 : ¬ v 352 := u3x0 (d13653 v h) b208 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x2 (d16465 v h) b208 b207 (neg2 b75)
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b507 : ¬ v 507 := u5x1 (d12046 v h) b475 b207 b206 b208
  have b243 : ¬ v 243 := u3x0 (d11414 v h) (neg2 b19) (neg2 b173)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b304 : ¬ v 304 := u7x0 (d12715 v h) b207 (neg2 b36) b208 (neg2 b102) b242 (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b61 : ¬ v 61 := u3x1 h.g27.c2429 (neg2 b476) b27
  have b79 : v 79 := u7x0 (d18188 v h) b179 b27 b5 b208 (neg2 b69) (neg2 b9)
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b508 : ¬ v 508 := u10x0 (d18499 v h) b27 b20 b208 (neg2 b69) b4 (neg2 b19) b5 (neg2 b6) (neg2 b9)
  have b24 : v 24 := u10x0 (d18500 v h) b213 (neg2 b79) b20 (neg2 b101) (neg2 b29) (neg2 b102) (neg2 b93) (neg2 b84) (neg2 b9)
  have b16 : ¬ v 16 := u4x1 h.g2.c186 (neg2 b6) (neg2 b19) (neg2 b24)
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b138 : ¬ v 138 := u11x0 (d18501 v h) b254 b508 (neg2 b377) (neg2 b79) b444 (neg2 b19) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b349 : ¬ v 349 := u3x0 h.g21.c1860 (neg2 b79) b21
  have b301 : ¬ v 301 := u3x0 h.g17.c1488 (neg2 b79) b21
  exact u10x10 (d18396 v h) (neg2 b93) b349 b301 b352 b304 b21 (neg2 b85) b508 b507 b10

theorem d18503 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ ¬ v 138 ∨ v 153 ∨ ¬ v 13 ∨ v 79 ∨ ¬ v 27 ∨ v 20 ∨ ¬ v 101 ∨ v 154 ∨ ¬ v 69 ∨ ¬ v 19 ∨ ¬ v 18 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b94 : ¬ v 94 := u5x0 (d13677 v h) (neg2 b19) (neg2 b138) (neg2 b18) (neg2 b173)
  have b333 : ¬ v 333 := u3x0 (d11516 v h) (neg2 b6) (neg2 b138)
  have b285 : ¬ v 285 := u3x0 (d12426 v h) (neg2 b138) (neg2 b173)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b26 : ¬ v 26 := u4x2 h.g3.c316 (neg2 b18) (neg2 b19) (neg2 b27)
  have b334 : ¬ v 334 := u3x0 h.g19.c1747 (neg2 b101) b26
  have b286 : ¬ v 286 := u3x0 h.g15.c1375 (neg2 b101) b26
  have b243 : ¬ v 243 := u3x0 (d11414 v h) (neg2 b19) (neg2 b173)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b152 : ¬ v 152 := u2x0 h.g9.c813 b85
  have b78 : v 78 := u6x0 (d9817 v h) (neg2 b74) b154 b153 b152 b26
  have b87 : ¬ v 87 := u7x1 (d18252 v h) (neg2 b92) b4 b153 b26 b152 (neg2 b101)
  have b411 : ¬ v 411 := u2x0 h.g24.c2160 (neg2 b78)
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b2 : v 2 := u10x3 (d14117 v h) b26 b331 b283 b333 b285 b411 (neg2 b101) (neg2 b62) (neg2 b69)
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b7 : v 7 := u10x1 (d13556 v h) b94 b20 (neg2 b73) (neg2 b57) b80 (neg2 b18) b222 (neg2 b2) b212
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b39 : ¬ v 39 := u4x3 h.g1.c105 (neg2 b7) (neg2 b13) (neg2 b36)
  have b16 : ¬ v 16 := u4x1 h.g2.c186 (neg2 b6) (neg2 b19) (neg2 b24)
  have b193 : ¬ v 193 := u2x0 h.g11.c970 b39
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b35 : v 35 := u6x4 (d9844 v h) b79 (neg2 b75) b193 b194 b192
  exact u13x13 (d18244 v h) (neg2 b35) (neg2 b138) b219 (neg2 b19) b334 b286 b26 b85 (neg2 b27) b159 b154 (neg2 b18) (neg2 b6)

theorem d18504 (v : Nat → Prop) (h : Inputs v) : ¬ v 138 ∨ v 81 ∨ v 153 ∨ ¬ v 13 ∨ v 79 ∨ ¬ v 27 ∨ v 20 ∨ ¬ v 101 ∨ ¬ v 69 ∨ ¬ v 19 ∨ ¬ v 18 ∨ ¬ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inl z))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b243 : ¬ v 243 := u3x0 (d11414 v h) (neg2 b19) (neg2 b173)
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b154 : ¬ v 154 := u2x0 h.g9.c819 b99
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b85 : v 85 := u13x0 (d18503 v h) (neg2 b138) b153 (neg2 b13) b79 (neg2 b27) b20 (neg2 b101) b154 (neg2 b69) (neg2 b19) (neg2 b18) (neg2 b6)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b24 : ¬ v 24 := u4x3 h.g2.c186 (neg2 b6) (neg2 b16) (neg2 b19)
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  exact u6x6 (d9864 v h) b80 (neg2 b73) b224 b223 b20 b222

theorem d18505 (v : Nat → Prop) (h : Inputs v) : v 81 ∨ v 153 ∨ ¬ v 13 ∨ v 79 ∨ ¬ v 27 ∨ v 20 ∨ ¬ v 101 ∨ v 91 ∨ ¬ v 69 ∨ ¬ v 19 ∨ ¬ v 18 ∨ ¬ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : ¬ v 81 := fun z => rejected (Or.inl z)
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b26 : ¬ v 26 := u4x2 h.g3.c316 (neg2 b18) (neg2 b19) (neg2 b27)
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b243 : ¬ v 243 := u3x0 (d11414 v h) (neg2 b19) (neg2 b173)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b138 : ¬ v 138 := u13x0 (d18504 v h) b81 b153 (neg2 b13) b79 (neg2 b27) b20 (neg2 b101) (neg2 b69) (neg2 b19) (neg2 b18) (neg2 b6) b10
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b16 : ¬ v 16 := u4x1 h.g2.c186 (neg2 b6) (neg2 b19) (neg2 b24)
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b253 : v 253 := u6x5 (d9884 v h) b81 (neg2 b72) b254 b10 b252
  have b14 : v 14 := u2x1 h.g14.c1218 (neg2 b253)
  have b95 : v 95 := u2x1 h.g14.c1216 (neg2 b253)
  have b1 : ¬ v 1 := u4x0 h.g0.c6 (neg2 b13) (neg2 b3) (neg2 b14)
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b58 : ¬ v 58 := u8x2 (d14259 v h) (neg2 b101) b1 b25 b327 b279 (neg2 b62) (neg2 b84)
  have b33 : ¬ v 33 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b35)
  exact u10x10 (d14242 v h) b58 b119 b25 (neg2 b27) b124 (neg2 b35) (neg2 b75) (neg2 b74) b33 b91

theorem d18506 (v : Nat → Prop) (h : Inputs v) : ¬ v 138 ∨ v 153 ∨ v 79 ∨ ¬ v 27 ∨ v 20 ∨ ¬ v 69 ∨ v 444 ∨ ¬ v 19 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b178 : v 178 := u6x5 (d9832 v h) b79 (neg2 b57) b179 b177 b5
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b81 : v 81 := u13x0 (d18505 v h) b153 (neg2 b13) b79 (neg2 b27) b20 (neg2 b101) b91 (neg2 b69) (neg2 b19) (neg2 b18) (neg2 b6) b10
  have b379 : v 379 := u2x0 h.g29.c2532 (neg2 b81)
  have b508 : ¬ v 508 := u2x0 h.g29.c2552 (neg2 b81)
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b507 : ¬ v 507 := u5x1 (d12046 v h) b475 b207 b206 b208
  have b243 : ¬ v 243 := u3x0 (d11414 v h) (neg2 b19) (neg2 b173)
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b154 : ¬ v 154 := u2x0 h.g9.c819 b99
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b339 : ¬ v 339 := u4x0 (d11567 v h) (neg2 b138) (neg2 b173) (neg2 b18)
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  have b85 : v 85 := u13x0 (d18503 v h) (neg2 b138) b153 (neg2 b13) b79 (neg2 b27) b20 (neg2 b101) b154 (neg2 b69) (neg2 b19) (neg2 b18) (neg2 b6)
  have b35 : v 35 := u10x1 (d14132 v h) (neg2 b81) b339 b291 b443 (neg2 b102) b444 (neg2 b62) b5 (neg2 b84)
  have b8 : v 8 := u9x0 (d15039 v h) b10 (neg2 b379) b508 b4 (neg2 b62) b507 (neg2 b85) b60
  exact u4x4 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b35) (neg2 b36)

theorem d18507 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ v 20 ∨ v 444 ∨ ¬ v 19 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b70 : ¬ v 70 := u2x0 (d18220 v h) b5
  have b68 : ¬ v 68 := u7x0 (d18493 v h) b444 (neg2 b19) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b69 : v 69 := u4x2 (d10396 v h) (neg2 b62) b68 b70
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b29 : v 29 := u4x2 (d16465 v h) b208 b207 (neg2 b75)
  have b27 : v 27 := u8x0 (d18502 v h) b20 b444 (neg2 b19) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b21 : ¬ v 21 := u4x1 h.g3.c323 (neg2 b19) (neg2 b27) (neg2 b29)
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b507 : ¬ v 507 := u5x1 (d12046 v h) b475 b207 b206 b208
  have b243 : ¬ v 243 := u3x0 (d11414 v h) (neg2 b19) (neg2 b173)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b178 : v 178 := u6x5 (d9832 v h) b79 (neg2 b57) b179 b177 b5
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b153 : ¬ v 153 := u2x0 h.g9.c818 b31
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  have b81 : v 81 := u13x0 (d18505 v h) b153 (neg2 b13) b79 (neg2 b27) b20 (neg2 b101) b91 (neg2 b69) (neg2 b19) (neg2 b18) (neg2 b6) b10
  have b411 : ¬ v 411 := u2x0 h.g24.c2163 (neg2 b81)
  have b612 : ¬ v 612 := u2x0 h.g39.c3436 (neg2 b81)
  have b508 : ¬ v 508 := u2x0 h.g29.c2552 (neg2 b81)
  have b379 : v 379 := u2x0 h.g29.c2532 (neg2 b81)
  have b138 : ¬ v 138 := u12x0 (d18506 v h) b153 b79 (neg2 b27) b20 (neg2 b69) b444 (neg2 b19) b5 (neg2 b18) (neg2 b6) b10
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : v 8 := u9x0 (d15039 v h) b10 (neg2 b379) b508 b4 (neg2 b62) b507 (neg2 b85) b60
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b193 : v 193 := u6x2 (d9844 v h) b79 (neg2 b75) b194 b35 b192
  exact u16x16 (d15165 v h) (neg2 b193) (neg2 b9) (neg2 b102) (neg2 b2) b21 b411 b575 b612 b508 (neg2 b379) b576 (neg2 b381) b60 b10 b33 b59

theorem d18508 (v : Nat → Prop) (h : Inputs v) : ¬ v 138 ∨ v 20 ∨ v 444 ∨ ¬ v 19 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b79 : v 79 := u8x0 (d18507 v h) b20 b444 (neg2 b19) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b377 : v 377 := u2x0 h.g26.c2278 (neg2 b79)
  have b70 : ¬ v 70 := u2x0 (d18220 v h) b5
  have b68 : ¬ v 68 := u7x0 (d18493 v h) b444 (neg2 b19) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b69 : v 69 := u4x2 (d10396 v h) (neg2 b62) b68 b70
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x2 (d16465 v h) b208 b207 (neg2 b75)
  have b243 : ¬ v 243 := u3x0 (d11414 v h) (neg2 b19) (neg2 b173)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b94 : ¬ v 94 := u5x0 (d13677 v h) (neg2 b19) (neg2 b138) (neg2 b18) (neg2 b173)
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b24 : v 24 := u10x0 (d18500 v h) b213 (neg2 b79) b20 (neg2 b101) (neg2 b29) (neg2 b102) (neg2 b93) (neg2 b84) (neg2 b9)
  have b16 : ¬ v 16 := u4x1 h.g2.c186 (neg2 b6) (neg2 b19) (neg2 b24)
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b81 : v 81 := u12x2 (d18498 v h) (neg2 b138) b254 (neg2 b377) (neg2 b79) b208 (neg2 b69) b4 (neg2 b19) b5 (neg2 b6) (neg2 b9)
  have b508 : v 508 := u11x2 (d18501 v h) (neg2 b138) b254 (neg2 b377) (neg2 b79) b444 (neg2 b19) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  exact u2x2 h.g29.c2552 (neg2 b508) (neg2 b81)

theorem d18509 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 444 ∨ ¬ v 19 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b70 : ¬ v 70 := u2x0 (d18220 v h) b5
  have b68 : ¬ v 68 := u7x0 (d18493 v h) b444 (neg2 b19) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b69 : v 69 := u4x2 (d10396 v h) (neg2 b62) b68 b70
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b27 : v 27 := u8x0 (d18502 v h) b20 b444 (neg2 b19) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b79 : v 79 := u8x0 (d18507 v h) b20 b444 (neg2 b19) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b138 : ¬ v 138 := u8x0 (d18508 v h) b20 b444 (neg2 b19) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b328 : ¬ v 328 := u3x0 h.g19.c1702 (neg2 b101) b25
  have b280 : ¬ v 280 := u3x0 h.g15.c1330 (neg2 b101) b25
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  exact u7x7 (d18199 v h) (neg2 b79) b373 b280 b328 (neg2 b2) (neg2 b137) (neg2 b69)

theorem d18510 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ v 27 ∨ v 35 ∨ ¬ v 20 ∨ v 208 ∨ v 243 ∨ ¬ v 69 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b29 : v 29 := u4x2 (d16465 v h) b208 b207 (neg2 b75)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b179 : v 179 := u7x1 (d18188 v h) b79 b27 b5 b208 (neg2 b69) (neg2 b9)
  have b100 : v 100 := u2x1 h.g10.c929 (neg2 b179)
  have b98 : ¬ v 98 := u2x1 h.g10.c930 (neg2 b179)
  have b21 : v 21 := u5x1 (d10006 v h) (neg2 b100) b243 b242 b241
  have b2 : ¬ v 2 := u4x0 h.g0.c38 (neg2 b9) (neg2 b18) (neg2 b21)
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b58 : ¬ v 58 := u6x3 (d18182 v h) b2 b26 (neg2 b6) (neg2 b101) (neg2 b69)
  have b25 : v 25 := u7x2 (d18201 v h) (neg2 b179) b118 b58 b243 (neg2 b29) (neg2 b69)
  have b33 : v 33 := u8x1 (d16960 v h) b98 b123 b58 (neg2 b62) (neg2 b36) (neg2 b20) (neg2 b69)
  exact u10x10 (d12050 v h) b86 b35 b27 (neg2 b25) (neg2 b75) (neg2 b74) b79 (neg2 b33) b194 b189

theorem d18511 (v : Nat → Prop) (h : Inputs v) : ¬ v 98 ∨ v 157 ∨ v 259 ∨ v 81 ∨ v 333 ∨ v 285 ∨ v 411 ∨ v 334 ∨ v 286 ∨ ¬ v 20 ∨ v 144 ∨ v 159 ∨ v 208 ∨ ¬ v 69 ∨ v 4 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b98 : v 98 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inl z))
  have b259 : ¬ v 259 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b285 : ¬ v 285 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b334 : ¬ v 334 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b286 : ¬ v 286 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b144 : ¬ v 144 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b7 : v 7 := u5x1 (d10323 v h) (neg2 b98) b208 b207 b206
  have b21 : ¬ v 21 := u5x2 (d14967 v h) (neg2 b98) b208 (neg2 b20) (neg2 b69)
  have b2 : ¬ v 2 := u4x0 h.g0.c37 (neg2 b7) (neg2 b18) (neg2 b20)
  have b257 : v 257 := u6x4 (d9888 v h) b81 (neg2 b73) b259 b21 b258
  have b78 : v 78 := u11x0 (d13958 v h) (neg2 b75) (neg2 b57) b2 b34 (neg2 b7) b159 b144 (neg2 b36) b157 b142
  have b88 : v 88 := u2x1 h.g14.c1227 (neg2 b257)
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  exact u11x11 (d14354 v h) (neg2 b88) b331 b283 (neg2 b62) b334 b286 b34 b333 b285 b411 b60

theorem d18512 (v : Nat → Prop) (h : Inputs v) : ¬ v 138 ∨ v 27 ∨ v 444 ∨ ¬ v 19 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b76 : v 76 := u1x0 (d17277 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b77 : v 77 := u1x0 (d17293 v h) 
  have b70 : ¬ v 70 := u2x0 (d18220 v h) b5
  have b68 : ¬ v 68 := u7x0 (d18493 v h) b444 (neg2 b19) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b69 : v 69 := u4x2 (d10396 v h) (neg2 b62) b68 b70
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b243 : ¬ v 243 := u3x0 (d11414 v h) (neg2 b19) (neg2 b173)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b20 : v 20 := u7x0 (d18509 v h) b444 (neg2 b19) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b35 : ¬ v 35 := u4x2 h.g4.c350 (neg2 b19) (neg2 b20) (neg2 b36)
  have b79 : v 79 := u11x0 (d18510 v h) b27 b35 (neg2 b20) b208 b243 (neg2 b69) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b411 : ¬ v 411 := u2x0 h.g24.c2161 (neg2 b79)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b61 : ¬ v 61 := u3x1 h.g27.c2429 (neg2 b476) b27
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b8 : ¬ v 8 := u4x1 h.g2.c182 (neg2 b6) (neg2 b19) (neg2 b20)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b133 : ¬ v 133 := u2x0 h.g8.c720 b91
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b339 : ¬ v 339 := u4x0 (d11567 v h) (neg2 b138) (neg2 b173) (neg2 b18)
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  have b285 : ¬ v 285 := u3x0 (d12426 v h) (neg2 b138) (neg2 b173)
  have b333 : ¬ v 333 := u3x0 (d11516 v h) (neg2 b6) (neg2 b138)
  have b58 : ¬ v 58 := u10x1 (d14193 v h) b27 (neg2 b101) b444 b443 b339 b291 (neg2 b62) b5 (neg2 b84)
  have b81 : ¬ v 81 := u10x0 (d14132 v h) b35 b339 b291 b443 (neg2 b102) b444 (neg2 b62) b5 (neg2 b84)
  have b254 : v 254 := u12x1 (d18498 v h) (neg2 b138) b81 (neg2 b377) (neg2 b79) b208 (neg2 b69) b4 (neg2 b19) b5 (neg2 b6) (neg2 b9)
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b24 : ¬ v 24 := u4x3 h.g2.c186 (neg2 b6) (neg2 b16) (neg2 b19)
  have b114 : ¬ v 114 := u2x0 h.g7.c669 b24
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b112 : v 112 := u6x5 (d9789 v h) (neg2 b79) (neg2 b73) b114 b113 b17
  have b33 : v 33 := u9x7 (d15098 v h) b58 b123 b114 b124 (neg2 b36) (neg2 b20) (neg2 b62) (neg2 b69)
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b157 : ¬ v 157 := u2x0 h.g9.c829 b38
  have b98 : ¬ v 98 := u16x0 (d18511 v h) b157 b259 b81 b333 b285 b411 b334 b286 (neg2 b20) b144 b159 b208 (neg2 b69) b4 (neg2 b18)
  have b134 : ¬ v 134 := u2x0 h.g8.c723 b98
  have b44 : ¬ v 44 := u11x7 (d17035 v h) b58 b98 b91 (neg2 b75) (neg2 b73) (neg2 b76) b124 (neg2 b36) (neg2 b20) (neg2 b69)
  have b425 : ¬ v 425 := u2x0 h.g25.c2226 b44
  have b426 : v 426 := u5x3 (d9909 v h) (neg2 b62) (neg2 b378) b8 b425
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b49 : ¬ v 49 := u4x2 h.g6.c535 (neg2 b33) (neg2 b36) (neg2 b52)
  have b54 : ¬ v 54 := u4x3 h.g4.c412 (neg2 b20) (neg2 b22) (neg2 b52)
  have b132 : v 132 := u6x2 (d9804 v h) b58 (neg2 b77) b133 b49 b134
  exact u2x2 h.g8.c719 (neg2 b132) b54

theorem d18513 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 444 ∨ ¬ v 19 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b20 : v 20 := u7x0 (d18509 v h) b444 (neg2 b19) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b8 : ¬ v 8 := u4x1 h.g2.c182 (neg2 b6) (neg2 b19) (neg2 b20)
  have b35 : ¬ v 35 := u4x2 h.g4.c350 (neg2 b19) (neg2 b20) (neg2 b36)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b70 : ¬ v 70 := u2x0 (d18220 v h) b5
  have b68 : ¬ v 68 := u7x0 (d18493 v h) b444 (neg2 b19) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b69 : v 69 := u4x2 (d10396 v h) (neg2 b62) b68 b70
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b507 : ¬ v 507 := u5x1 (d12046 v h) b475 b207 b206 b208
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b243 : ¬ v 243 := u3x0 (d11414 v h) (neg2 b19) (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b79 : v 79 := u11x0 (d18510 v h) b27 b35 (neg2 b20) b208 b243 (neg2 b69) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b379 : v 379 := u2x0 h.g29.c2530 (neg2 b79)
  have b138 : ¬ v 138 := u8x0 (d18512 v h) b27 b444 (neg2 b19) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b88 : ¬ v 88 := u3x1 h.g8.c764 (neg2 b137) b34
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b24 : ¬ v 24 := u8x2 (d14226 v h) (neg2 b2) b213 (neg2 b18) (neg2 b20) (neg2 b57) b80 b212
  have b508 : v 508 := u9x3 (d15039 v h) b8 b10 (neg2 b379) b4 (neg2 b62) b507 (neg2 b85) b60
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  exact u6x6 (d9888 v h) b81 (neg2 b73) b259 b21 b257 b258

theorem d18514 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 153 ∨ ¬ v 39 ∨ ¬ v 13 ∨ v 26 ∨ ¬ v 27 ∨ ¬ v 20 ∨ v 154 ∨ ¬ v 69 ∨ v 444 ∨ ¬ v 19 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : ¬ v 58 := fun z => rejected (Or.inl z)
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inl z))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b7 : ¬ v 7 := u4x0 h.g1.c105 (neg2 b13) (neg2 b36) (neg2 b39)
  have b98 : ¬ v 98 := u5x0 (d10323 v h) b7 b208 b207 b206
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b33 : v 33 := u8x1 (d16960 v h) b98 b123 b58 (neg2 b62) (neg2 b36) (neg2 b20) (neg2 b69)
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b1 : ¬ v 1 := u4x0 h.g1.c90 (neg2 b13) (neg2 b33) (neg2 b39)
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b323 : ¬ v 323 := u7x0 (d12609 v h) b444 b1 b5 b17 b540 (neg2 b84)
  have b30 : ¬ v 30 := u4x3 h.g3.c324 (neg2 b19) (neg2 b22) (neg2 b27)
  have b78 : ¬ v 78 := u10x4 (d14356 v h) b7 b323 b1 b540 (neg2 b62) b443 b444 b5 (neg2 b84)
  have b152 : ¬ v 152 := u2x0 h.g9.c815 b30
  exact u6x6 (d9817 v h) b78 (neg2 b74) b154 b153 b152 b26

theorem d18515 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ v 444 ∨ ¬ v 19 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b70 : ¬ v 70 := u2x0 (d18220 v h) b5
  have b68 : ¬ v 68 := u7x0 (d18493 v h) b444 (neg2 b19) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b69 : v 69 := u4x2 (d10396 v h) (neg2 b62) b68 b70
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b243 : ¬ v 243 := u3x0 (d11414 v h) (neg2 b19) (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b29 : v 29 := u4x2 (d16465 v h) b208 b207 (neg2 b75)
  have b27 : v 27 := u7x0 (d18513 v h) b444 (neg2 b19) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b21 : ¬ v 21 := u4x1 h.g3.c323 (neg2 b19) (neg2 b27) (neg2 b29)
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b26 : ¬ v 26 := u4x2 h.g3.c316 (neg2 b18) (neg2 b19) (neg2 b27)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b20 : v 20 := u7x0 (d18509 v h) b444 (neg2 b19) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b35 : ¬ v 35 := u4x2 h.g4.c350 (neg2 b19) (neg2 b20) (neg2 b36)
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b154 : ¬ v 154 := u2x0 h.g9.c819 b99
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b178 : v 178 := u6x5 (d9832 v h) b79 (neg2 b57) b179 b177 b5
  have b193 : v 193 := u6x2 (d9844 v h) b79 (neg2 b75) b194 b35 b192
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b23 : ¬ v 23 := u4x1 h.g4.c357 (neg2 b20) (neg2 b36) (neg2 b39)
  have b153 : ¬ v 153 := u2x0 h.g9.c818 b31
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b576 : ¬ v 576 := u2x0 h.g35.c3056 b65
  have b58 : v 58 := u12x0 (d18514 v h) b153 (neg2 b39) (neg2 b13) b26 (neg2 b27) (neg2 b20) b154 (neg2 b69) b444 (neg2 b19) b5
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b2 : v 2 := u6x0 (d18182 v h) b26 (neg2 b6) (neg2 b58) (neg2 b101) (neg2 b69)
  have b578 : ¬ v 578 := u6x0 (d17660 v h) b23 b17 b444 (neg2 b58) b443
  have b59 : v 59 := u11x6 (d18349 v h) b576 (neg2 b93) (neg2 b2) b17 (neg2 b20) (neg2 b58) (neg2 b378) b5 b444 (neg2 b18)
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b339 : ¬ v 339 := u3x0 (d11847 v h) b10 (neg2 b59)
  have b445 : ¬ v 445 := u3x0 h.g26.c2314 (neg2 b311) b23
  have b335 : ¬ v 335 := u7x4 (d10079 v h) b5 (neg2 b84) b340 b337 b339 b336
  exact u4x4 (d10342 v h) b335 b445 b443 b444

theorem d18516 (v : Nat → Prop) (h : Inputs v) : ¬ v 138 ∨ v 444 ∨ ¬ v 19 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b79 : v 79 := u7x0 (d18515 v h) b444 (neg2 b19) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b411 : ¬ v 411 := u2x0 h.g24.c2161 (neg2 b79)
  have b377 : v 377 := u2x0 h.g26.c2278 (neg2 b79)
  have b70 : ¬ v 70 := u2x0 (d18220 v h) b5
  have b68 : ¬ v 68 := u7x0 (d18493 v h) b444 (neg2 b19) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b69 : v 69 := u4x2 (d10396 v h) (neg2 b62) b68 b70
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b29 : v 29 := u4x2 (d16465 v h) b208 b207 (neg2 b75)
  have b27 : v 27 := u7x0 (d18513 v h) b444 (neg2 b19) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b21 : ¬ v 21 := u4x1 h.g3.c323 (neg2 b19) (neg2 b27) (neg2 b29)
  have b243 : ¬ v 243 := u3x0 (d11414 v h) (neg2 b19) (neg2 b173)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b20 : v 20 := u7x0 (d18509 v h) b444 (neg2 b19) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b35 : ¬ v 35 := u4x2 h.g4.c350 (neg2 b19) (neg2 b20) (neg2 b36)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b108 : ¬ v 108 := u2x0 h.g7.c650 b91
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b339 : ¬ v 339 := u4x0 (d11567 v h) (neg2 b138) (neg2 b173) (neg2 b18)
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  have b285 : ¬ v 285 := u3x0 (d12426 v h) (neg2 b138) (neg2 b173)
  have b333 : ¬ v 333 := u3x0 (d11516 v h) (neg2 b6) (neg2 b138)
  have b81 : ¬ v 81 := u10x0 (d14132 v h) b35 b339 b291 b443 (neg2 b102) b444 (neg2 b62) b5 (neg2 b84)
  have b58 : ¬ v 58 := u9x0 (d14290 v h) b444 (neg2 b62) (neg2 b102) b339 b291 b35 b5 (neg2 b84)
  have b254 : v 254 := u12x1 (d18498 v h) (neg2 b138) b81 (neg2 b377) (neg2 b79) b208 (neg2 b69) b4 (neg2 b19) b5 (neg2 b6) (neg2 b9)
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b24 : ¬ v 24 := u4x3 h.g2.c186 (neg2 b6) (neg2 b16) (neg2 b19)
  have b114 : ¬ v 114 := u2x0 h.g7.c669 b24
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b112 : v 112 := u6x5 (d9789 v h) (neg2 b79) (neg2 b73) b114 b113 b17
  have b257 : v 257 := u6x4 (d9888 v h) b81 (neg2 b73) b259 b21 b258
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b88 : v 88 := u2x1 h.g14.c1227 (neg2 b257)
  have b30 : ¬ v 30 := u4x3 h.g3.c324 (neg2 b19) (neg2 b22) (neg2 b27)
  have b12 : ¬ v 12 := u4x1 h.g2.c184 (neg2 b6) (neg2 b19) (neg2 b22)
  have b157 : ¬ v 157 := u2x0 h.g9.c828 (neg2 b88)
  have b117 : ¬ v 117 := u2x0 h.g7.c677 b30
  have b107 : ¬ v 107 := u2x0 h.g7.c649 b12
  have b98 : ¬ v 98 := u16x0 (d18511 v h) b157 b259 b81 b333 b285 b411 b334 b286 (neg2 b20) b144 b159 b208 (neg2 b69) b4 (neg2 b18)
  have b25 : v 25 := u6x4 (d9793 v h) b58 (neg2 b74) b119 b117 b118
  have b109 : ¬ v 109 := u2x0 h.g7.c653 b98
  have b3 : ¬ v 3 := u4x0 h.g2.c198 (neg2 b6) (neg2 b25) (neg2 b27)
  exact u6x6 (d9784 v h) b58 (neg2 b72) b109 b108 b3 b107

theorem d18517 (v : Nat → Prop) (h : Inputs v) : v 444 ∨ ¬ v 19 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : ¬ v 444 := fun z => rejected (Or.inl z)
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b70 : ¬ v 70 := u2x0 (d18220 v h) b5
  have b68 : ¬ v 68 := u7x0 (d18493 v h) b444 (neg2 b19) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b69 : v 69 := u4x2 (d10396 v h) (neg2 b62) b68 b70
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b20 : v 20 := u7x0 (d18509 v h) b444 (neg2 b19) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b27 : v 27 := u7x0 (d18513 v h) b444 (neg2 b19) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b79 : v 79 := u7x0 (d18515 v h) b444 (neg2 b19) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b138 : ¬ v 138 := u7x0 (d18516 v h) b444 (neg2 b19) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b328 : ¬ v 328 := u3x0 h.g19.c1702 (neg2 b101) b25
  have b280 : ¬ v 280 := u3x0 h.g15.c1330 (neg2 b101) b25
  exact u7x7 (d18199 v h) (neg2 b79) b373 b280 b328 (neg2 b2) (neg2 b137) (neg2 b69)

theorem d18518 (v : Nat → Prop) (h : Inputs v) : ¬ v 138 ∨ v 60 ∨ v 8 ∨ ¬ v 444 ∨ ¬ v 19 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b207 : ¬ v 207 := u2x1 h.g41.c3767 (neg2 b138)
  have b411 : v 411 := u4x2 (d13658 v h) (neg2 b444) (neg2 b138) b60
  have b208 : ¬ v 208 := u3x0 h.g12.c1045 (neg2 b92) b8
  have b379 : ¬ v 379 := u3x1 h.g24.c2169 (neg2 b411) b10
  have b29 : v 29 := u4x2 (d16465 v h) b208 b207 (neg2 b75)
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b21 : ¬ v 21 := u4x1 h.g3.c323 (neg2 b19) (neg2 b27) (neg2 b29)
  exact u3x3 h.g26.c2304 (neg2 b444) (neg2 b63) b21

theorem d18519 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 102 ∨ ¬ v 382 ∨ ¬ v 378 ∨ v 60 ∨ v 612 ∨ v 508 ∨ v 34 ∨ ¬ v 20 ∨ ¬ v 19 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b507 : ¬ v 507 := u3x0 h.g29.c2545 (neg2 b376) b34
  have b8 : ¬ v 8 := u4x1 h.g2.c182 (neg2 b6) (neg2 b19) (neg2 b20)
  have b40 : ¬ v 40 := u4x3 h.g4.c358 (neg2 b20) (neg2 b24) (neg2 b36)
  have b16 : ¬ v 16 := u4x1 h.g2.c186 (neg2 b6) (neg2 b19) (neg2 b24)
  have b281 : ¬ v 281 := u7x0 (d8780 v h) b507 b40 b34 b612 b508 (neg2 b102)
  have b425 : ¬ v 425 := u2x0 h.g25.c2224 b281
  have b441 : ¬ v 441 := u2x0 h.g25.c2268 b281
  have b426 : v 426 := u5x3 (d9909 v h) (neg2 b62) (neg2 b378) b8 b425
  have b442 : v 442 := u5x2 (d9924 v h) b60 (neg2 b382) b16 b441
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b56 : v 56 := u2x1 h.g26.c2273 (neg2 b442)
  exact u4x4 h.g5.c414 (neg2 b20) (neg2 b24) (neg2 b52) (neg2 b56)

theorem d18520 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ v 17 ∨ v 25 ∨ ¬ v 58 ∨ ¬ v 378 ∨ v 208 ∨ v 607 ∨ v 608 ∨ v 60 ∨ v 612 ∨ v 508 ∨ v 34 ∨ v 576 ∨ ¬ v 20 ∨ ¬ v 19 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b607 : ¬ v 607 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b382 : v 382 := u2x0 h.g37.c3248 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b243 : ¬ v 243 := u3x0 (d11414 v h) (neg2 b19) (neg2 b173)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b24 : ¬ v 24 := u11x0 (d18519 v h) (neg2 b102) (neg2 b382) (neg2 b378) b60 b612 b508 b34 (neg2 b20) (neg2 b19) (neg2 b6)
  have b375 : v 375 := u9x0 (d17736 v h) b24 (neg2 b101) (neg2 b93) b608 b25 b17 b576 (neg2 b58)
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b610 : ¬ v 610 := u3x0 h.g38.c3412 (neg2 b323) b25
  have b317 : ¬ v 317 := u6x1 (d10205 v h) b24 b576 b578 b575 (neg2 b93)
  exact u5x5 (d10263 v h) b317 b610 b608 (neg2 b101) b607

theorem d18521 (v : Nat → Prop) (h : Inputs v) : v 69 ∨ v 208 ∨ ¬ v 444 ∨ ¬ v 19 ∨ v 70 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : ¬ v 69 := fun z => rejected (Or.inl z)
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b8 : ¬ v 8 := u4x1 h.g2.c182 (neg2 b6) (neg2 b19) (neg2 b20)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b26 : ¬ v 26 := u4x2 h.g3.c316 (neg2 b18) (neg2 b19) (neg2 b27)
  have b60 : ¬ v 60 := u3x1 h.g27.c2428 (neg2 b476) b26
  have b138 : ¬ v 138 := u6x0 (d18518 v h) b60 b8 (neg2 b444) (neg2 b19) b10
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b607 : ¬ v 607 := u3x0 h.g38.c3388 (neg2 b376) b26
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b507 : ¬ v 507 := u3x0 h.g29.c2545 (neg2 b376) b34
  have b28 : ¬ v 28 := u4x3 h.g3.c322 (neg2 b19) (neg2 b20) (neg2 b27)
  have b608 : ¬ v 608 := u3x0 h.g38.c3399 (neg2 b62) b28
  have b35 : ¬ v 35 := u4x2 h.g4.c350 (neg2 b19) (neg2 b20) (neg2 b36)
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b508 : ¬ v 508 := u3x0 h.g29.c2555 (neg2 b61) b35
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b382 : v 382 := u2x0 h.g37.c3248 (neg2 b58)
  have b85 : ¬ v 85 := u9x7 (d15039 v h) b8 b10 (neg2 b379) b508 b4 (neg2 b62) b507 b60
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  have b2 : v 2 := u4x0 (d15548 v h) b137 (neg2 b58) b138
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b81 : ¬ v 81 := u3x1 h.g8.c757 (neg2 b136) b34
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b17 : ¬ v 17 := u4x2 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b19)
  have b173 : ¬ v 173 := u16x0 (d18520 v h) b17 b25 (neg2 b58) (neg2 b378) b208 b607 b608 b60 b612 b508 b34 b576 (neg2 b20) (neg2 b19) (neg2 b6)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b433 : ¬ v 433 := u8x0 (d17839 v h) b34 (neg2 b86) b508 b548 b21 b547 b507
  have b434 : ¬ v 434 := u8x0 (d17927 v h) (neg2 b86) b508 b34 b548 b547 b507 b21
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b12 : v 12 := u5x2 (d9916 v h) b60 (neg2 b380) b434 b433
  have b102 : v 102 := u11x1 (d18489 v h) b137 b252 b257 b138 b34 (neg2 b68) (neg2 b19) (neg2 b18) (neg2 b6) (neg2 b9)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b24 : ¬ v 24 := u11x0 (d18519 v h) (neg2 b102) (neg2 b382) (neg2 b378) b60 b612 b508 b34 (neg2 b20) (neg2 b19) (neg2 b6)
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b258 : v 258 := u6x5 (d9888 v h) b81 (neg2 b73) b259 b21 b257
  have b93 : ¬ v 93 := u2x1 h.g14.c1231 (neg2 b258)
  have b23 : v 23 := u2x1 h.g14.c1232 (neg2 b258)
  have b193 : ¬ v 193 := u2x0 h.g11.c968 b93
  have b13 : ¬ v 13 := u4x1 h.g0.c40 (neg2 b2) (neg2 b18) (neg2 b23)
  have b192 : v 192 := u6x5 (d9844 v h) b79 (neg2 b75) b193 b194 b35
  have b323 : v 323 := u7x5 (d10984 v h) (neg2 b58) b13 (neg2 b23) b7 (neg2 b20) b59
  have b38 : v 38 := u2x1 h.g11.c967 (neg2 b192)
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b550 : ¬ v 550 := u3x0 h.g32.c2777 (neg2 b323) b17
  have b33 : ¬ v 33 := u4x2 h.g2.c229 (neg2 b3) (neg2 b12) (neg2 b38)
  have b317 : ¬ v 317 := u6x0 (d17538 v h) b24 b578 b550 (neg2 b58) (neg2 b444)
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  exact u4x4 (d10271 v h) b317 b614 b612 (neg2 b102)

theorem d18522 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ v 138 ∨ v 60 ∨ v 8 ∨ ¬ v 444 ∨ v 4 ∨ ¬ v 18 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b507 : ¬ v 507 := u3x0 h.g29.c2545 (neg2 b376) b34
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b63 : v 63 := u9x0 (d14484 v h) b10 b4 (neg2 b62) b544 b507 b8 (neg2 b85) b60
  exact u3x3 h.g26.c2304 (neg2 b444) (neg2 b63) b21

theorem d18523 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ v 283 ∨ v 331 ∨ v 21 ∨ v 81 ∨ v 333 ∨ v 285 ∨ ¬ v 382 ∨ ¬ v 378 ∨ v 60 ∨ v 612 ∨ v 508 ∨ v 34 ∨ ¬ v 20 ∨ ¬ v 19 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inl z))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b285 : ¬ v 285 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b8 : ¬ v 8 := u4x1 h.g2.c182 (neg2 b6) (neg2 b19) (neg2 b20)
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u3x0 (d11414 v h) (neg2 b19) (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b24 : ¬ v 24 := u11x0 (d18519 v h) (neg2 b102) (neg2 b382) (neg2 b378) b60 b612 b508 b34 (neg2 b20) (neg2 b19) (neg2 b6)
  have b88 : ¬ v 88 := u11x0 (d14354 v h) b331 b283 (neg2 b62) b334 b286 b34 b333 b285 b411 b60
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  exact u6x6 (d9888 v h) b81 (neg2 b73) b259 b21 b257 b258

theorem d18524 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b70 : ¬ v 70 := u2x0 (d18220 v h) b5
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b444 : v 444 := u6x0 (d18517 v h) (neg2 b19) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b65 : ¬ v 65 := u3x0 (d17518 v h) (neg2 b19) (neg2 b444)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b35 : ¬ v 35 := u4x2 h.g4.c350 (neg2 b19) (neg2 b20) (neg2 b36)
  have b8 : ¬ v 8 := u4x1 h.g2.c182 (neg2 b6) (neg2 b19) (neg2 b20)
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b26 : ¬ v 26 := u4x2 h.g3.c316 (neg2 b18) (neg2 b19) (neg2 b27)
  have b508 : ¬ v 508 := u3x0 h.g29.c2555 (neg2 b61) b35
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b60 : ¬ v 60 := u3x1 h.g27.c2428 (neg2 b476) b26
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b507 : ¬ v 507 := u3x0 h.g29.c2545 (neg2 b376) b34
  have b579 : ¬ v 579 := u3x0 h.g35.c3091 (neg2 b376) b26
  have b138 : ¬ v 138 := u6x0 (d18518 v h) b60 b8 (neg2 b444) (neg2 b19) b10
  have b69 : ¬ v 69 := u8x0 (d18522 v h) b138 b60 b8 (neg2 b444) b4 (neg2 b18) (neg2 b9)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b208 : v 208 := u8x1 (d18521 v h) b69 (neg2 b444) (neg2 b19) b70 (neg2 b18) (neg2 b6) (neg2 b9)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b382 : v 382 := u2x0 h.g37.c3248 (neg2 b58)
  have b285 : ¬ v 285 := u3x0 h.g15.c1368 (neg2 b94) b26
  have b333 : ¬ v 333 := u3x0 h.g19.c1740 (neg2 b94) b26
  have b85 : ¬ v 85 := u9x7 (d15039 v h) b8 b10 (neg2 b379) b508 b4 (neg2 b62) b507 b60
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  have b2 : v 2 := u4x0 (d15548 v h) b137 (neg2 b58) b138
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b81 : ¬ v 81 := u3x1 h.g8.c757 (neg2 b136) b34
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b17 : ¬ v 17 := u4x2 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b19)
  have b173 : ¬ v 173 := u16x0 (d18523 v h) b283 b331 b21 b81 b333 b285 (neg2 b382) (neg2 b378) b60 b612 b508 b34 (neg2 b20) (neg2 b19) (neg2 b6)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b433 : ¬ v 433 := u8x0 (d17839 v h) b34 (neg2 b86) b508 b548 b21 b547 b507
  have b434 : ¬ v 434 := u8x0 (d17927 v h) (neg2 b86) b508 b34 b548 b547 b507 b21
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b12 : v 12 := u5x2 (d9916 v h) b60 (neg2 b380) b434 b433
  have b102 : v 102 := u11x1 (d18489 v h) b137 b252 b257 b138 b34 (neg2 b68) (neg2 b19) (neg2 b18) (neg2 b6) (neg2 b9)
  have b30 : ¬ v 30 := u4x3 h.g2.c212 (neg2 b6) (neg2 b12) (neg2 b27)
  have b24 : ¬ v 24 := u11x0 (d18519 v h) (neg2 b102) (neg2 b382) (neg2 b378) b60 b612 b508 b34 (neg2 b20) (neg2 b19) (neg2 b6)
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b258 : v 258 := u6x5 (d9888 v h) b81 (neg2 b73) b259 b21 b257
  have b23 : v 23 := u2x1 h.g14.c1232 (neg2 b258)
  have b13 : ¬ v 13 := u4x1 h.g0.c40 (neg2 b2) (neg2 b18) (neg2 b23)
  have b323 : v 323 := u7x5 (d10984 v h) (neg2 b58) b13 (neg2 b23) b7 (neg2 b20) b59
  have b550 : ¬ v 550 := u3x0 h.g32.c2777 (neg2 b323) b17
  have b582 : ¬ v 582 := u3x0 h.g35.c3115 (neg2 b323) b25
  have b305 : v 305 := u5x0 (d10143 v h) (neg2 b86) b548 b547 b550
  exact u6x6 (d10211 v h) b30 (neg2 b305) b582 b579 (neg2 b94) b580

theorem d18525 (v : Nat → Prop) (h : Inputs v) : ¬ v 138 ∨ ¬ v 79 ∨ v 179 ∨ ¬ v 101 ∨ ¬ v 29 ∨ v 27 ∨ v 20 ∨ v 444 ∨ v 19 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b70 : ¬ v 70 := u2x0 (d18220 v h) b5
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b69 : ¬ v 69 := u7x6 (d18191 v h) b19 (neg2 b79) b292 b340 b5 b444
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b379 : v 379 := u2x0 h.g29.c2530 (neg2 b79)
  have b443 : ¬ v 443 := u2x0 h.g26.c2287 (neg2 b79)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b61 : ¬ v 61 := u3x1 h.g27.c2429 (neg2 b476) b27
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b339 : ¬ v 339 := u4x0 (d11567 v h) (neg2 b138) (neg2 b173) (neg2 b18)
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  have b87 : ¬ v 87 := u9x1 (d18217 v h) (neg2 b138) (neg2 b58) b443 b27 (neg2 b101) b5 b444 (neg2 b18)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b86 : ¬ v 86 := u9x2 (d10521 v h) (neg2 b79) b336 b19 b340 b292 b288 b291 b339
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b178 : v 178 := u6x5 (d9833 v h) (neg2 b58) (neg2 b57) b179 b177 b5
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b15 : ¬ v 15 := u12x0 (d18229 v h) (neg2 b24) (neg2 b13) (neg2 b93) b27 b576 (neg2 b101) (neg2 b58) b443 (neg2 b29) b444 (neg2 b9)
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b7 : v 7 := u6x2 (d9856 v h) b80 (neg2 b57) b213 b212 b214
  have b28 : ¬ v 28 := u4x2 h.g0.c75 (neg2 b7) (neg2 b9) (neg2 b29)
  have b608 : ¬ v 608 := u3x0 h.g38.c3399 (neg2 b62) b28
  have b335 : ¬ v 335 := u9x0 (d18046 v h) b19 b27 b31 b608 b576 (neg2 b101) (neg2 b93) (neg2 b58)
  have b23 : v 23 := u10x0 (d18055 v h) b31 b608 b576 (neg2 b101) b27 (neg2 b93) b444 (neg2 b58) b443
  have b458 : ¬ v 458 := u2x0 h.g27.c2353 b335
  have b462 : ¬ v 462 := u2x0 h.g27.c2364 b335
  have b21 : ¬ v 21 := u4x2 h.g0.c52 (neg2 b9) (neg2 b13) (neg2 b23)
  have b457 : v 457 := u5x3 (d9933 v h) (neg2 b62) (neg2 b378) b20 b458
  have b461 : v 461 := u5x3 (d9936 v h) b61 (neg2 b379) b21 b462
  have b44 : v 44 := u2x1 h.g27.c2352 (neg2 b457)
  have b45 : v 45 := u2x1 h.g27.c2363 (neg2 b461)
  exact u4x4 h.g1.c131 (neg2 b7) (neg2 b9) (neg2 b44) (neg2 b45)

theorem d18526 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ ¬ v 58 ∨ v 337 ∨ v 289 ∨ ¬ v 379 ∨ v 443 ∨ ¬ v 378 ∨ v 179 ∨ ¬ v 101 ∨ ¬ v 29 ∨ v 27 ∨ v 20 ∨ v 444 ∨ v 19 ∨ v 5 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b61 : ¬ v 61 := u3x1 h.g27.c2429 (neg2 b476) b27
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b86 : ¬ v 86 := u9x4 (d17888 v h) b19 b292 b340 (neg2 b93) b289 b337 b444 b443
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b87 : ¬ v 87 := u10x2 (d14136 v h) (neg2 b58) b27 b291 b339 b443 (neg2 b101) b444 (neg2 b62) b5
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b178 : v 178 := u6x5 (d9833 v h) (neg2 b58) (neg2 b57) b179 b177 b5
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b15 : ¬ v 15 := u12x0 (d18229 v h) (neg2 b24) (neg2 b13) (neg2 b93) b27 b576 (neg2 b101) (neg2 b58) b443 (neg2 b29) b444 (neg2 b9)
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b7 : v 7 := u6x2 (d9856 v h) b80 (neg2 b57) b213 b212 b214
  have b28 : ¬ v 28 := u4x2 h.g0.c75 (neg2 b7) (neg2 b9) (neg2 b29)
  have b608 : ¬ v 608 := u3x0 h.g38.c3399 (neg2 b62) b28
  have b335 : ¬ v 335 := u9x0 (d18046 v h) b19 b27 b31 b608 b576 (neg2 b101) (neg2 b93) (neg2 b58)
  have b23 : v 23 := u10x0 (d18055 v h) b31 b608 b576 (neg2 b101) b27 (neg2 b93) b444 (neg2 b58) b443
  have b458 : ¬ v 458 := u2x0 h.g27.c2353 b335
  have b462 : ¬ v 462 := u2x0 h.g27.c2364 b335
  have b21 : ¬ v 21 := u4x2 h.g0.c52 (neg2 b9) (neg2 b13) (neg2 b23)
  have b457 : v 457 := u5x3 (d9933 v h) (neg2 b62) (neg2 b378) b20 b458
  have b461 : v 461 := u5x3 (d9936 v h) b61 (neg2 b379) b21 b462
  have b44 : v 44 := u2x1 h.g27.c2352 (neg2 b457)
  have b45 : v 45 := u2x1 h.g27.c2363 (neg2 b461)
  exact u4x4 h.g1.c131 (neg2 b7) (neg2 b9) (neg2 b44) (neg2 b45)

theorem d18527 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 4 ∨ ¬ v 16 ∨ v 608 ∨ ¬ v 63 ∨ ¬ v 85 ∨ v 3 ∨ v 544 ∨ ¬ v 68 ∨ v 543 ∨ v 411 ∨ ¬ v 101 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b60 : ¬ v 60 := u3x1 h.g27.c2428 (neg2 b476) b26
  have b329 : ¬ v 329 := u10x0 (d18338 v h) b608 b4 (neg2 b16) b544 b26 (neg2 b85) b3 (neg2 b101) (neg2 b68)
  have b323 : ¬ v 323 := u7x0 (d18341 v h) b4 b544 b60 (neg2 b85) b3 b543
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b413 : v 413 := u5x3 (d10426 v h) (neg2 b63) b10 b414 b411
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b275 : ¬ v 275 := u3x1 h.g24.c2183 (neg2 b413) b3
  exact u2x2 h.g23.c2056 (neg2 b374) b275

theorem d18528 (v : Nat → Prop) (h : Inputs v) : v 60 ∨ v 25 ∨ v 2 ∨ v 4 ∨ v 608 ∨ ¬ v 85 ∨ v 3 ∨ v 544 ∨ ¬ v 172 ∨ v 138 ∨ ¬ v 58 ∨ v 543 ∨ v 443 ∨ ¬ v 101 ∨ v 27 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : ¬ v 60 := fun z => rejected (Or.inl z)
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b323 : ¬ v 323 := u7x0 (d18341 v h) b4 b544 b60 (neg2 b85) b3 b543
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b610 : v 610 := u6x4 (d4432 v h) (neg2 b58) b375 b608 b25 (neg2 b101)
  have b445 : ¬ v 445 := u7x4 (d16146 v h) b2 (neg2 b172) b138 (neg2 b374) (neg2 b58) b60
  have b335 : ¬ v 335 := u3x1 h.g38.c3414 (neg2 b610) b27
  exact u4x4 (d10342 v h) b335 b445 b443 b444

theorem d18529 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ v 13 ∨ ¬ v 34 ∨ ¬ v 26 ∨ ¬ v 508 ∨ ¬ v 85 ∨ ¬ v 24 ∨ ¬ v 11 ∨ ¬ v 86 ∨ ¬ v 68 ∨ ¬ v 79 ∨ ¬ v 102 ∨ ¬ v 101 ∨ ¬ v 29 ∨ v 547 ∨ v 27 ∨ v 20 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b360 : ¬ v 360 := u1x0 (d17301 v h) 
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b361 : ¬ v 361 := u3x0 h.g22.c1949 (neg2 b58) b13
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b310 : ¬ v 310 := u3x0 h.g17.c1556 (neg2 b101) b30
  have b358 : ¬ v 358 := u3x0 h.g21.c1928 (neg2 b101) b30
  have b443 : ¬ v 443 := u2x0 h.g26.c2287 (neg2 b79)
  have b548 : ¬ v 548 := u3x0 h.g32.c2764 (neg2 b62) b20
  have b31 : v 31 := u16x3 (d18100 v h) (neg2 b15) (neg2 b24) b13 (neg2 b11) (neg2 b79) b20 (neg2 b101) b27 (neg2 b29) (neg2 b85) (neg2 b86) b444 (neg2 b18) (neg2 b68) (neg2 b9)
  have b22 : ¬ v 22 := u4x2 h.g0.c55 (neg2 b11) (neg2 b15) (neg2 b24)
  have b23 : ¬ v 23 := u4x1 h.g3.c320 (neg2 b18) (neg2 b26) (neg2 b31)
  have b39 : ¬ v 39 := u4x3 h.g5.c432 (neg2 b26) (neg2 b31) (neg2 b34)
  have b355 : ¬ v 355 := u3x0 h.g21.c1905 (neg2 b79) b22
  have b307 : ¬ v 307 := u3x0 h.g17.c1533 (neg2 b79) b22
  have b311 : ¬ v 311 := u8x0 (d18253 v h) (neg2 b86) b22 b23 b548 b547 b443 b444
  have b364 : ¬ v 364 := u3x0 h.g22.c1975 (neg2 b102) b39
  have b65 : ¬ v 65 := u3x1 h.g29.c2558 (neg2 b508) b39
  have b359 : v 359 := u10x3 (d18082 v h) b65 b307 b355 b311 b310 b358 b548 (neg2 b86) (neg2 b58)
  exact u6x6 (d10110 v h) b23 (neg2 b86) b364 (neg2 b359) b361 b360

theorem d18530 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ v 21 ∨ v 612 ∨ v 35 ∨ ¬ v 11 ∨ ¬ v 86 ∨ ¬ v 379 ∨ ¬ v 378 ∨ ¬ v 102 ∨ v 61 ∨ v 20 ∨ v 19 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b547 : ¬ v 547 := u3x0 h.g31.c2754 (neg2 b377) b19
  have b548 : ¬ v 548 := u3x0 h.g32.c2764 (neg2 b62) b20
  have b38 : ¬ v 38 := u4x3 h.g1.c104 (neg2 b7) (neg2 b11) (neg2 b36)
  have b335 : ¬ v 335 := u9x0 (d13547 v h) b38 b35 (neg2 b102) b612 b547 b548 b19 (neg2 b86)
  have b458 : ¬ v 458 := u2x0 h.g27.c2353 b335
  have b462 : ¬ v 462 := u2x0 h.g27.c2364 b335
  have b457 : v 457 := u5x3 (d9933 v h) (neg2 b62) (neg2 b378) b20 b458
  have b461 : v 461 := u5x3 (d9936 v h) b61 (neg2 b379) b21 b462
  have b44 : v 44 := u2x1 h.g27.c2352 (neg2 b457)
  have b45 : v 45 := u2x1 h.g27.c2363 (neg2 b461)
  exact u4x4 h.g1.c131 (neg2 b7) (neg2 b9) (neg2 b44) (neg2 b45)

theorem d18531 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 34 ∨ ¬ v 26 ∨ ¬ v 16 ∨ ¬ v 508 ∨ ¬ v 85 ∨ ¬ v 24 ∨ ¬ v 11 ∨ ¬ v 86 ∨ ¬ v 68 ∨ ¬ v 79 ∨ ¬ v 102 ∨ ¬ v 101 ∨ ¬ v 29 ∨ v 547 ∨ v 27 ∨ v 20 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b28 : ¬ v 28 := u4x1 h.g5.c429 (neg2 b26) (neg2 b34) (neg2 b36)
  have b580 : ¬ v 580 := u3x0 h.g35.c3102 (neg2 b62) b28
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b310 : ¬ v 310 := u3x0 h.g17.c1556 (neg2 b101) b30
  have b358 : ¬ v 358 := u3x0 h.g21.c1928 (neg2 b101) b30
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b13 : v 13 := u20x1 (d18529 v h) (neg2 b15) (neg2 b34) (neg2 b26) (neg2 b508) (neg2 b85) (neg2 b24) (neg2 b11) (neg2 b86) (neg2 b68) (neg2 b79) (neg2 b102) (neg2 b101) (neg2 b29) b547 b27 b20 b444 (neg2 b18) (neg2 b9)
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b14 : ¬ v 14 := u4x2 h.g0.c28 (neg2 b13) (neg2 b15) (neg2 b16)
  have b23 : ¬ v 23 := u4x2 h.g0.c56 (neg2 b13) (neg2 b15) (neg2 b24)
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b316 : ¬ v 316 := u3x0 h.g18.c1602 (neg2 b101) b31
  have b364 : ¬ v 364 := u3x0 h.g22.c1974 (neg2 b101) b31
  exact u15x15 (d18094 v h) b23 (neg2 b15) b65 b14 b364 b316 b580 b310 b358 (neg2 b11) (neg2 b79) b20 (neg2 b85) (neg2 b86) (neg2 b58)

theorem d18532 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 35 ∨ ¬ v 11 ∨ ¬ v 172 ∨ v 138 ∨ ¬ v 68 ∨ ¬ v 79 ∨ ¬ v 102 ∨ ¬ v 101 ∨ ¬ v 29 ∨ v 27 ∨ v 20 ∨ v 444 ∨ v 19 ∨ ¬ v 18 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b443 : ¬ v 443 := u2x0 h.g26.c2287 (neg2 b79)
  have b337 : ¬ v 337 := u3x0 h.g20.c1770 (neg2 b79) b19
  have b289 : ¬ v 289 := u3x0 h.g16.c1398 (neg2 b79) b19
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b95 : ¬ v 95 := u9x1 (d18265 v h) b35 b19 (neg2 b86) (neg2 b102) b289 b337 b443 b444
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b94 : ¬ v 94 := u11x2 (d13563 v h) b27 (neg2 b101) b337 b289 b443 b444 b336 b288 b19 (neg2 b86)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b17 : v 17 := u3x2 h.g7.c617 (neg2 b68) (neg2 b79)
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b3 : ¬ v 3 := u10x1 (d18289 v h) b94 (neg2 b17) b222 b253 b252 b217 b20 (neg2 b68) b10
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b137 : v 137 := u4x1 (d10378 v h) (neg2 b62) b136 b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b64 : ¬ v 64 := u3x1 h.g28.c2431 (neg2 b476) b30
  have b544 : ¬ v 544 := u2x0 h.g31.c2718 b64
  have b223 : ¬ v 223 := u2x0 h.g12.c1092 b94
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b543 : ¬ v 543 := u2x0 h.g31.c2706 (neg2 b79)
  have b379 : v 379 := u2x0 h.g29.c2530 (neg2 b79)
  have b411 : ¬ v 411 := u2x0 h.g24.c2161 (neg2 b79)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b61 : ¬ v 61 := u3x1 h.g27.c2429 (neg2 b476) b27
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b547 : ¬ v 547 := u3x0 h.g31.c2754 (neg2 b377) b19
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b612 : ¬ v 612 := u3x0 (d13544 v h) (neg2 b508) (neg2 b476)
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b4 : ¬ v 4 := u4x0 h.g2.c181 (neg2 b16) (neg2 b18) (neg2 b24)
  have b26 : v 26 := u13x0 (d18527 v h) b4 (neg2 b16) b608 (neg2 b63) (neg2 b85) b3 b544 (neg2 b68) b543 b411 (neg2 b101) b10
  have b2 : ¬ v 2 := u4x0 h.g0.c66 (neg2 b9) (neg2 b26) (neg2 b29)
  have b25 : ¬ v 25 := u4x2 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b26)
  have b60 : v 60 := u16x0 (d18528 v h) b25 b2 b4 b608 (neg2 b85) b3 b544 (neg2 b172) b138 (neg2 b58) b543 b443 (neg2 b101) b27 b444
  have b34 : v 34 := u3x2 h.g29.c2554 (neg2 b508) (neg2 b60)
  have b15 : ¬ v 15 := u20x0 (d18531 v h) (neg2 b34) (neg2 b26) (neg2 b16) (neg2 b508) (neg2 b85) (neg2 b24) (neg2 b11) (neg2 b86) (neg2 b68) (neg2 b79) (neg2 b102) (neg2 b101) (neg2 b29) b547 b27 b20 b444 (neg2 b18) (neg2 b9)
  have b21 : ¬ v 21 := u4x1 h.g3.c318 (neg2 b18) (neg2 b26) (neg2 b29)
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b7 : ¬ v 7 := u13x0 (d18530 v h) b21 b612 b35 (neg2 b11) (neg2 b86) (neg2 b379) (neg2 b378) (neg2 b102) b61 b20 b19 (neg2 b9)
  exact u6x6 (d9856 v h) b80 (neg2 b57) b7 b213 b212 b214

theorem d18533 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 11 ∨ ¬ v 172 ∨ v 138 ∨ ¬ v 68 ∨ ¬ v 79 ∨ ¬ v 102 ∨ ¬ v 101 ∨ ¬ v 29 ∨ v 507 ∨ v 27 ∨ v 20 ∨ v 444 ∨ v 19 ∨ ¬ v 18 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b289 : ¬ v 289 := u3x0 h.g16.c1398 (neg2 b79) b19
  have b443 : ¬ v 443 := u2x0 h.g26.c2287 (neg2 b79)
  have b337 : ¬ v 337 := u3x0 h.g20.c1770 (neg2 b79) b19
  have b94 : ¬ v 94 := u11x2 (d13563 v h) b27 (neg2 b101) b337 b289 b443 b444 b336 b288 b19 (neg2 b86)
  have b223 : ¬ v 223 := u2x0 h.g12.c1092 b94
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b17 : v 17 := u3x2 h.g7.c617 (neg2 b68) (neg2 b79)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b61 : ¬ v 61 := u3x1 h.g27.c2429 (neg2 b476) b27
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b547 : ¬ v 547 := u3x0 h.g31.c2754 (neg2 b377) b19
  have b575 : ¬ v 575 := u3x0 h.g34.c3051 (neg2 b377) b19
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b95 : ¬ v 95 := u9x1 (d18265 v h) b35 b19 (neg2 b86) (neg2 b102) b289 b337 b443 b444
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b3 : ¬ v 3 := u10x1 (d18289 v h) b94 (neg2 b17) b222 b253 b252 b217 b20 (neg2 b68) b10
  have b508 : ¬ v 508 := u16x0 (d18532 v h) b35 (neg2 b11) (neg2 b172) b138 (neg2 b68) (neg2 b79) (neg2 b102) (neg2 b101) (neg2 b29) b27 b20 b444 b19 (neg2 b18) (neg2 b9)
  have b21 : v 21 := u12x5 (d13453 v h) b20 b547 b508 b443 b575 b444 b19 (neg2 b86) b507 (neg2 b62) (neg2 b75)
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b32 : ¬ v 32 := u4x3 h.g4.c333 (neg2 b21) (neg2 b24) (neg2 b29)
  have b60 : ¬ v 60 := u3x1 h.g27.c2428 (neg2 b476) b26
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b33 : v 33 := u6x5 (d15407 v h) b3 b508 (neg2 b58) b60 b10
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b40 : ¬ v 40 := u4x3 h.g4.c343 (neg2 b17) (neg2 b24) (neg2 b33)
  exact u8x8 (d4989 v h) (neg2 b102) b35 b40 b612 b508 b443 (neg2 b377) b444

theorem d18535 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ ¬ v 34 ∨ ¬ v 26 ∨ ¬ v 508 ∨ ¬ v 85 ∨ v 8 ∨ ¬ v 11 ∨ v 212 ∨ ¬ v 86 ∨ ¬ v 68 ∨ v 59 ∨ ¬ v 79 ∨ ¬ v 102 ∨ ¬ v 101 ∨ ¬ v 29 ∨ v 27 ∨ v 20 ∨ v 444 ∨ v 19 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b360 : ¬ v 360 := u1x0 (d17301 v h) 
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b17 : v 17 := u3x2 h.g7.c617 (neg2 b68) (neg2 b79)
  have b33 : ¬ v 33 := u4x2 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b34)
  have b612 : ¬ v 612 := u3x0 (d13544 v h) (neg2 b508) (neg2 b476)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b289 : ¬ v 289 := u3x0 h.g16.c1398 (neg2 b79) b19
  have b443 : ¬ v 443 := u2x0 h.g26.c2287 (neg2 b79)
  have b337 : ¬ v 337 := u3x0 h.g20.c1770 (neg2 b79) b19
  have b94 : ¬ v 94 := u11x2 (d13563 v h) b27 (neg2 b101) b337 b289 b443 b444 b336 b288 b19 (neg2 b86)
  have b223 : ¬ v 223 := u2x0 h.g12.c1092 b94
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b591 : ¬ v 591 := u2x0 h.g36.c3209 (neg2 b79)
  have b587 : ¬ v 587 := u2x0 h.g36.c3167 (neg2 b79)
  have b381 : v 381 := u2x0 h.g33.c2953 (neg2 b79)
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b31 : v 31 := u21x2 (d18103 v h) (neg2 b24) b13 b8 (neg2 b11) (neg2 b79) b20 (neg2 b101) b212 b27 (neg2 b29) (neg2 b85) (neg2 b86) b289 b337 (neg2 b6) b444 (neg2 b18) b443 (neg2 b68) (neg2 b9)
  have b361 : ¬ v 361 := u3x0 h.g22.c1949 (neg2 b58) b13
  have b23 : ¬ v 23 := u4x1 h.g3.c320 (neg2 b18) (neg2 b26) (neg2 b31)
  have b39 : ¬ v 39 := u4x3 h.g5.c432 (neg2 b26) (neg2 b31) (neg2 b34)
  have b364 : ¬ v 364 := u3x0 h.g22.c1975 (neg2 b102) b39
  have b65 : ¬ v 65 := u3x1 h.g29.c2558 (neg2 b508) b39
  have b311 : ¬ v 311 := u8x0 (d18266 v h) b33 b39 b612 b13 (neg2 b102) (neg2 b381) b59
  have b359 : ¬ v 359 := u6x3 (d10110 v h) b23 (neg2 b86) b364 b361 b360
  have b588 : ¬ v 588 := u2x0 h.g36.c3179 b65
  have b592 : ¬ v 592 := u2x0 h.g36.c3221 b65
  have b96 : ¬ v 96 := u4x1 (d10223 v h) b359 b587 b588
  have b97 : ¬ v 97 := u4x1 (d10231 v h) b311 b592 b591
  have b291 : ¬ v 291 := u2x0 h.g16.c1409 b96
  have b339 : ¬ v 339 := u2x0 h.g20.c1781 b97
  exact u12x12 (d5256 v h) b19 b339 b291 (neg2 b86) b444 b340 b292 b289 b337 b443 b336 b288

theorem d18536 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 8 ∨ ¬ v 11 ∨ ¬ v 172 ∨ v 138 ∨ ¬ v 68 ∨ v 59 ∨ ¬ v 79 ∨ ¬ v 102 ∨ ¬ v 101 ∨ ¬ v 29 ∨ v 27 ∨ v 20 ∨ v 444 ∨ v 19 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b17 : v 17 := u3x2 h.g7.c617 (neg2 b68) (neg2 b79)
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b289 : ¬ v 289 := u3x0 h.g16.c1398 (neg2 b79) b19
  have b443 : ¬ v 443 := u2x0 h.g26.c2287 (neg2 b79)
  have b337 : ¬ v 337 := u3x0 h.g20.c1770 (neg2 b79) b19
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b94 : ¬ v 94 := u11x2 (d13563 v h) b27 (neg2 b101) b337 b289 b443 b444 b336 b288 b19 (neg2 b86)
  have b3 : ¬ v 3 := u9x6 (d13633 v h) b87 b94 b8 b80 (neg2 b73) (neg2 b72) b20 (neg2 b17)
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b137 : v 137 := u4x1 (d10378 v h) (neg2 b62) b136 b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b223 : ¬ v 223 := u2x0 h.g12.c1092 b94
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b219 : v 219 := u6x3 (d9860 v h) b80 (neg2 b72) b218 b8 b217
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b4 : ¬ v 4 := u4x0 h.g2.c181 (neg2 b16) (neg2 b18) (neg2 b24)
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b64 : ¬ v 64 := u3x1 h.g28.c2431 (neg2 b476) b30
  have b544 : ¬ v 544 := u2x0 h.g31.c2718 b64
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b591 : ¬ v 591 := u2x0 h.g36.c3209 (neg2 b79)
  have b587 : ¬ v 587 := u2x0 h.g36.c3167 (neg2 b79)
  have b543 : ¬ v 543 := u2x0 h.g31.c2706 (neg2 b79)
  have b411 : ¬ v 411 := u2x0 h.g24.c2161 (neg2 b79)
  have b61 : ¬ v 61 := u3x1 h.g27.c2429 (neg2 b476) b27
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b607 : ¬ v 607 := u3x0 h.g38.c3389 (neg2 b377) b27
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b26 : v 26 := u13x0 (d18527 v h) b4 (neg2 b16) b608 (neg2 b63) (neg2 b85) b3 b544 (neg2 b68) b543 b411 (neg2 b101) b10
  have b2 : ¬ v 2 := u4x0 h.g0.c66 (neg2 b9) (neg2 b26) (neg2 b29)
  have b25 : ¬ v 25 := u4x2 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b26)
  have b60 : v 60 := u16x0 (d18528 v h) b25 b2 b4 b608 (neg2 b85) b3 b544 (neg2 b172) b138 (neg2 b58) b543 b443 (neg2 b101) b27 b444
  have b34 : v 34 := u3x2 h.g29.c2554 (neg2 b508) (neg2 b60)
  have b13 : v 13 := u22x0 (d18535 v h) (neg2 b34) (neg2 b26) (neg2 b508) (neg2 b85) b8 (neg2 b11) b212 (neg2 b86) (neg2 b68) b59 (neg2 b79) (neg2 b102) (neg2 b101) (neg2 b29) b27 b20 b444 b19 (neg2 b18) (neg2 b6) (neg2 b9)
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b339 : v 339 := u13x1 (d18106 v h) b19 b608 b31 (neg2 b101) b27 (neg2 b86) b289 b337 b444 b607 b587 b443
  have b592 : ¬ v 592 := u2x0 h.g36.c3221 b65
  have b97 : v 97 := u2x1 h.g20.c1781 (neg2 b339)
  have b311 : v 311 := u4x0 (d10231 v h) (neg2 b97) b592 b591
  have b23 : v 23 := u8x2 (d17896 v h) (neg2 b311) b31 b608 (neg2 b101) b27 b444 (neg2 b58)
  have b14 : v 14 := u8x2 (d18105 v h) (neg2 b311) b608 b31 b30 (neg2 b101) (neg2 b85) (neg2 b58)
  exact u4x4 h.g2.c196 (neg2 b14) (neg2 b16) (neg2 b23) (neg2 b24)

theorem d18537 (v : Nat → Prop) (h : Inputs v) : v 208 ∨ v 27 ∨ v 20 ∨ v 444 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : ¬ v 208 := fun z => rejected (Or.inl z)
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b19 : ¬ v 19 := u5x0 (d18524 v h) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b61 : ¬ v 61 := u3x1 h.g27.c2429 (neg2 b476) b27
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b547 : ¬ v 547 := u3x0 h.g31.c2754 (neg2 b377) b19
  have b575 : ¬ v 575 := u3x0 h.g34.c3051 (neg2 b377) b19
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b70 : ¬ v 70 := u2x0 (d18220 v h) b5
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b507 : ¬ v 507 := u5x1 (d10324 v h) (neg2 b476) b208 b207 b206
  have b100 : ¬ v 100 := u5x0 (d10322 v h) b20 b208 b207 b206
  have b29 : v 29 := u4x2 (d16465 v h) b208 b207 (neg2 b75)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b79 : v 79 := u10x0 (d18462 v h) b179 (neg2 b29) b208 b27 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b443 : ¬ v 443 := u2x0 h.g26.c2287 (neg2 b79)
  have b379 : v 379 := u2x0 h.g29.c2530 (neg2 b79)
  have b289 : ¬ v 289 := u3x0 h.g16.c1398 (neg2 b79) b19
  have b337 : ¬ v 337 := u3x0 h.g20.c1770 (neg2 b79) b19
  have b69 : ¬ v 69 := u7x6 (d18191 v h) b19 (neg2 b79) b292 b340 b5 b444
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b17 : v 17 := u3x2 h.g7.c617 (neg2 b68) (neg2 b79)
  have b138 : ¬ v 138 := u12x0 (d18525 v h) (neg2 b79) b179 (neg2 b101) (neg2 b29) b27 b20 b444 b19 b5 (neg2 b18) (neg2 b9)
  have b173 : ¬ v 173 := u16x0 (d18526 v h) (neg2 b58) b337 b289 (neg2 b379) b443 (neg2 b378) b179 (neg2 b101) (neg2 b29) b27 b20 b444 b19 b5 (neg2 b9)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b93 : ¬ v 93 := u9x3 (d17888 v h) b19 b292 b340 (neg2 b86) b289 b337 b444 b443
  have b94 : ¬ v 94 := u11x2 (d13563 v h) b27 (neg2 b101) b337 b289 b443 b444 b336 b288 b19 (neg2 b86)
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b223 : ¬ v 223 := u2x0 h.g12.c1092 b94
  have b177 : v 177 := u6x3 (d9833 v h) (neg2 b58) (neg2 b57) b179 b5 b178
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b11 : v 11 := u2x1 h.g10.c925 (neg2 b177)
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b35 : v 35 := u16x0 (d18533 v h) (neg2 b11) (neg2 b172) b138 (neg2 b68) (neg2 b79) (neg2 b102) (neg2 b101) (neg2 b29) b507 b27 b20 b444 b19 (neg2 b18) (neg2 b9)
  have b8 : ¬ v 8 := u4x1 h.g2.c238 (neg2 b6) (neg2 b35) (neg2 b36)
  have b3 : ¬ v 3 := u9x6 (d13633 v h) b87 b94 b8 b80 (neg2 b73) (neg2 b72) b20 (neg2 b17)
  have b219 : v 219 := u6x3 (d9860 v h) b80 (neg2 b72) b218 b8 b217
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b4 : ¬ v 4 := u4x0 h.g2.c181 (neg2 b16) (neg2 b18) (neg2 b24)
  have b137 : v 137 := u4x1 (d10378 v h) (neg2 b62) b136 b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b508 : ¬ v 508 := u18x0 (d18536 v h) b8 (neg2 b11) (neg2 b172) b138 (neg2 b68) b59 (neg2 b79) (neg2 b102) (neg2 b101) (neg2 b29) b27 b20 b444 b19 (neg2 b18) (neg2 b6) (neg2 b9)
  have b21 : v 21 := u12x5 (d13453 v h) b20 b547 b508 b443 b575 b444 b19 (neg2 b86) b507 (neg2 b62) (neg2 b75)
  have b60 : v 60 := u9x8 (d15039 v h) b8 b10 (neg2 b379) b508 b4 (neg2 b62) b507 (neg2 b85)
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  exact u3x3 h.g27.c2428 (neg2 b476) (neg2 b60) b26

theorem d18538 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ ¬ v 23 ∨ ¬ v 11 ∨ v 219 ∨ v 214 ∨ v 289 ∨ v 337 ∨ v 217 ∨ v 212 ∨ v 443 ∨ ¬ v 379 ∨ ¬ v 86 ∨ ¬ v 68 ∨ v 138 ∨ v 339 ∨ v 291 ∨ ¬ v 208 ∨ v 547 ∨ v 575 ∨ v 20 ∨ v 444 ∨ v 19 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b219 : ¬ v 219 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b17 : v 17 := u7x0 (d18278 v h) b19 (neg2 b86) b20 (neg2 b58) b443 b444
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b63 : ¬ v 63 := u3x1 h.g27.c2430 (neg2 b476) b29
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b21 : v 21 := u12x5 (d13453 v h) b20 b547 b508 b443 b575 b444 b19 (neg2 b86) b507 (neg2 b62) (neg2 b75)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b35 : v 35 := u12x0 (d5708 v h) b19 b444 b336 b288 (neg2 b102) b339 b291 (neg2 b86) b289 b337 b443
  have b2 : ¬ v 2 := u4x0 h.g0.c38 (neg2 b9) (neg2 b18) (neg2 b21)
  have b13 : ¬ v 13 := u4x1 h.g0.c52 (neg2 b9) (neg2 b21) (neg2 b23)
  have b8 : ¬ v 8 := u4x1 h.g2.c238 (neg2 b6) (neg2 b35) (neg2 b36)
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b218 : v 218 := u6x2 (d9860 v h) b80 (neg2 b72) b219 b8 b217
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b7 : v 7 := u6x2 (d9856 v h) b80 (neg2 b57) b213 b212 b214
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b38 : ¬ v 38 := u4x3 h.g1.c104 (neg2 b7) (neg2 b11) (neg2 b36)
  have b3 : ¬ v 3 := u4x0 h.g2.c174 (neg2 b14) (neg2 b17) (neg2 b23)
  have b4 : ¬ v 4 := u4x0 h.g2.c180 (neg2 b14) (neg2 b18) (neg2 b23)
  have b157 : ¬ v 157 := u2x0 h.g9.c829 b38
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b299 : ¬ v 299 := u7x4 (d11693 v h) (neg2 b62) (neg2 b379) b10 b8 b4 (neg2 b85)
  have b34 : v 34 := u6x5 (d9820 v h) b78 (neg2 b75) b158 b159 b157
  have b513 : ¬ v 513 := u2x0 h.g29.c2580 b299
  have b533 : ¬ v 533 := u2x0 h.g30.c2635 b299
  have b33 : ¬ v 33 := u4x2 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b34)
  have b49 : ¬ v 49 := u8x1 (d16653 v h) (neg2 b23) (neg2 b34) b533 (neg2 b17) b63 (neg2 b381) (neg2 b18)
  have b514 : v 514 := u4x2 (d9770 v h) b63 b513 b33
  exact u2x2 h.g29.c2585 (neg2 b514) b49

theorem d18539 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ ¬ v 508 ∨ ¬ v 29 ∨ ¬ v 23 ∨ ¬ v 11 ∨ v 289 ∨ v 337 ∨ ¬ v 17 ∨ ¬ v 68 ∨ ¬ v 208 ∨ v 27 ∨ v 548 ∨ v 444 ∨ v 19 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b276 : ¬ v 276 := u1x0 (d17284 v h) 
  have b612 : ¬ v 612 := u3x0 (d13544 v h) (neg2 b508) (neg2 b476)
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b64 : ¬ v 64 := u3x1 h.g28.c2431 (neg2 b476) b30
  have b544 : ¬ v 544 := u2x0 h.g31.c2718 b64
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b173 : ¬ v 173 := u3x0 h.g10.c908 (neg2 b94) b27
  have b378 : v 378 := u2x1 (d17489 v h) b173
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b101 : ¬ v 101 := u11x1 (d13563 v h) b27 (neg2 b94) b337 b289 b443 b444 b336 b288 b19 (neg2 b86)
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b339 : ¬ v 339 := u3x0 h.g20.c1785 (neg2 b94) b27
  have b291 : ¬ v 291 := u3x0 h.g16.c1413 (neg2 b94) b27
  have b61 : ¬ v 61 := u3x1 h.g27.c2429 (neg2 b476) b27
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b547 : ¬ v 547 := u3x0 h.g31.c2754 (neg2 b377) b19
  have b579 : ¬ v 579 := u3x0 h.g35.c3092 (neg2 b377) b27
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b35 : v 35 := u12x0 (d5708 v h) b19 b444 b336 b288 (neg2 b102) b339 b291 (neg2 b86) b289 b337 b443
  have b8 : ¬ v 8 := u4x1 h.g2.c238 (neg2 b6) (neg2 b35) (neg2 b36)
  have b218 : v 218 := u6x2 (d9860 v h) b80 (neg2 b72) b219 b8 b217
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b3 : ¬ v 3 := u4x0 h.g2.c174 (neg2 b14) (neg2 b17) (neg2 b23)
  have b39 : ¬ v 39 := u4x3 h.g2.c241 (neg2 b6) (neg2 b14) (neg2 b35)
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b65 : ¬ v 65 := u3x1 h.g29.c2558 (neg2 b508) b39
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b137 : v 137 := u4x1 (d10378 v h) (neg2 b62) b136 b138
  have b22 : v 22 := u11x0 (d18136 v h) b30 b548 b580 (neg2 b94) b27 (neg2 b86) b444 b579 b547 b443
  have b13 : ¬ v 13 := u14x1 (d18130 v h) (neg2 b11) (neg2 b23) b548 b580 (neg2 b94) b27 (neg2 b29) (neg2 b86) b444 b579 b547 b443 (neg2 b9)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b12 : ¬ v 12 := u4x0 h.g2.c194 (neg2 b14) (neg2 b22) (neg2 b23)
  have b1 : ¬ v 1 := u4x0 h.g0.c33 (neg2 b11) (neg2 b17) (neg2 b22)
  have b34 : v 34 := u11x0 (d18443 v h) b3 b158 (neg2 b35) b544 (neg2 b508) b159 (neg2 b85) b78 (neg2 b58) (neg2 b6)
  have b60 : v 60 := u6x5 (d15775 v h) b544 b12 (neg2 b85) b3 (neg2 b58)
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b33 : ¬ v 33 := u4x2 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b34)
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b311 : ¬ v 311 := u8x0 (d18266 v h) b33 b39 b612 b13 (neg2 b102) (neg2 b381) b59
  have b25 : ¬ v 25 := u4x2 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b26)
  have b582 : v 582 := u5x1 (d10207 v h) b311 b579 (neg2 b94) b580
  have b279 : ¬ v 279 := u3x0 h.g15.c1323 (neg2 b94) b25
  have b359 : v 359 := u2x1 h.g35.c3114 (neg2 b582)
  have b275 : ¬ v 275 := u7x6 (d10011 v h) b3 (neg2 b85) b280 b277 b276 b279
  have b406 : ¬ v 406 := u2x0 h.g24.c2135 (neg2 b359)
  have b405 : ¬ v 405 := u2x0 h.g24.c2131 b275
  exact u5x5 (d9724 v h) b59 (neg2 b381) b406 b405 b13

theorem d18540 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ ¬ v 14 ∨ ¬ v 29 ∨ ¬ v 23 ∨ ¬ v 11 ∨ v 214 ∨ ¬ v 94 ∨ v 547 ∨ v 27 ∨ v 548 ∨ v 444 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b173 : ¬ v 173 := u3x0 h.g10.c908 (neg2 b94) b27
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b378 : v 378 := u2x1 (d17489 v h) b173
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b61 : ¬ v 61 := u3x1 h.g27.c2429 (neg2 b476) b27
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b579 : ¬ v 579 := u3x0 h.g35.c3092 (neg2 b377) b27
  have b13 : ¬ v 13 := u4x1 h.g0.c26 (neg2 b11) (neg2 b12) (neg2 b14)
  have b22 : ¬ v 22 := u4x2 h.g2.c194 (neg2 b12) (neg2 b14) (neg2 b23)
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b580 : v 580 := u11x3 (d18136 v h) b22 b30 b548 (neg2 b94) b27 (neg2 b86) b444 b579 b547 b443
  have b7 : v 7 := u6x2 (d9856 v h) b80 (neg2 b57) b213 b212 b214
  have b28 : v 28 := u3x2 h.g35.c3102 (neg2 b580) (neg2 b62)
  exact u4x4 h.g0.c75 (neg2 b7) (neg2 b9) (neg2 b28) (neg2 b29)

theorem d18541 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 95 ∨ v 254 ∨ ¬ v 508 ∨ ¬ v 29 ∨ ¬ v 23 ∨ ¬ v 11 ∨ v 214 ∨ ¬ v 17 ∨ ¬ v 94 ∨ v 547 ∨ v 27 ∨ v 548 ∨ v 444 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b254 : ¬ v 254 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b64 : ¬ v 64 := u3x1 h.g28.c2431 (neg2 b476) b30
  have b544 : ¬ v 544 := u2x0 h.g31.c2718 b64
  have b70 : ¬ v 70 := u2x0 (d18220 v h) b5
  have b173 : ¬ v 173 := u3x0 h.g10.c908 (neg2 b94) b27
  have b69 : ¬ v 69 := u2x1 (d13597 v h) b173
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b378 : v 378 := u2x1 (d17489 v h) b173
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b61 : ¬ v 61 := u3x1 h.g27.c2429 (neg2 b476) b27
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b253 : v 253 := u6x5 (d9884 v h) b81 (neg2 b72) b254 b10 b252
  have b14 : v 14 := u2x1 h.g14.c1218 (neg2 b253)
  have b3 : ¬ v 3 := u4x0 h.g2.c174 (neg2 b14) (neg2 b17) (neg2 b23)
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b137 : v 137 := u4x1 (d10378 v h) (neg2 b62) b136 b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b12 : ¬ v 12 := u12x0 (d18540 v h) (neg2 b14) (neg2 b29) (neg2 b23) (neg2 b11) b214 (neg2 b94) b547 b27 b548 b444 (neg2 b9)
  have b60 : v 60 := u6x5 (d15775 v h) b544 b12 (neg2 b85) b3 (neg2 b58)
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b34 : v 34 := u3x2 h.g29.c2554 (neg2 b508) (neg2 b60)
  have b37 : ¬ v 37 := u4x3 h.g5.c430 (neg2 b26) (neg2 b29) (neg2 b34)
  have b584 : v 584 := u15x3 (d18453 v h) (neg2 b34) (neg2 b26) b35 (neg2 b63) (neg2 b95) (neg2 b17) b583 (neg2 b377) b443 b59 b5 (neg2 b29) b444 (neg2 b18)
  exact u3x3 h.g36.c3144 (neg2 b584) (neg2 b63) b37

theorem d18542 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 79 ∨ ¬ v 29 ∨ ¬ v 23 ∨ ¬ v 11 ∨ ¬ v 17 ∨ ¬ v 208 ∨ v 27 ∨ v 548 ∨ v 444 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b366 : ¬ v 366 := u1x0 (d17302 v h) 
  have b318 : ¬ v 318 := u1x0 (d17292 v h) 
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b64 : ¬ v 64 := u3x1 h.g28.c2431 (neg2 b476) b30
  have b544 : ¬ v 544 := u2x0 h.g31.c2718 b64
  have b19 : ¬ v 19 := u5x0 (d18524 v h) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b173 : ¬ v 173 := u3x0 h.g10.c908 (neg2 b94) b27
  have b378 : v 378 := u2x1 (d17489 v h) b173
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b70 : ¬ v 70 := u2x0 (d18220 v h) b5
  have b69 : ¬ v 69 := u2x1 (d13597 v h) b173
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b101 : ¬ v 101 := u11x1 (d13563 v h) b27 (neg2 b94) b337 b289 b443 b444 b336 b288 b19 (neg2 b86)
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b619 : ¬ v 619 := u2x0 h.g39.c3504 (neg2 b58)
  have b615 : ¬ v 615 := u2x0 h.g39.c3462 (neg2 b58)
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b339 : ¬ v 339 := u3x0 h.g20.c1785 (neg2 b94) b27
  have b291 : ¬ v 291 := u3x0 h.g16.c1413 (neg2 b94) b27
  have b61 : ¬ v 61 := u3x1 h.g27.c2429 (neg2 b476) b27
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b547 : ¬ v 547 := u3x0 h.g31.c2754 (neg2 b377) b19
  have b579 : ¬ v 579 := u3x0 h.g35.c3092 (neg2 b377) b27
  have b102 : ¬ v 102 := u17x0 (d18539 v h) (neg2 b508) (neg2 b29) (neg2 b23) (neg2 b11) b289 b337 (neg2 b17) (neg2 b68) (neg2 b208) b27 b548 b444 b19 (neg2 b18) (neg2 b6) (neg2 b9)
  have b254 : ¬ v 254 := u2x0 h.g14.c1219 b102
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b35 : v 35 := u17x0 (d18541 v h) (neg2 b95) b254 (neg2 b508) (neg2 b29) (neg2 b23) (neg2 b11) b214 (neg2 b17) (neg2 b94) b547 b27 b548 b444 b5 (neg2 b18) (neg2 b9)
  have b8 : ¬ v 8 := u4x1 h.g2.c238 (neg2 b6) (neg2 b35) (neg2 b36)
  have b218 : v 218 := u6x2 (d9860 v h) b80 (neg2 b72) b219 b8 b217
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b3 : ¬ v 3 := u4x0 h.g2.c174 (neg2 b14) (neg2 b17) (neg2 b23)
  have b39 : ¬ v 39 := u4x3 h.g2.c241 (neg2 b6) (neg2 b14) (neg2 b35)
  have b12 : ¬ v 12 := u12x0 (d18540 v h) (neg2 b14) (neg2 b29) (neg2 b23) (neg2 b11) b214 (neg2 b94) b547 b27 b548 b444 (neg2 b9)
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b65 : ¬ v 65 := u3x1 h.g29.c2558 (neg2 b508) b39
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b137 : v 137 := u4x1 (d10378 v h) (neg2 b62) b136 b138
  have b22 : v 22 := u11x0 (d18136 v h) b30 b548 b580 (neg2 b94) b27 (neg2 b86) b444 b579 b547 b443
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b60 : v 60 := u6x5 (d15775 v h) b544 b12 (neg2 b85) b3 (neg2 b58)
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b34 : v 34 := u3x2 h.g29.c2554 (neg2 b508) (neg2 b60)
  have b24 : ¬ v 24 := u17x0 (d18137 v h) (neg2 b22) (neg2 b26) (neg2 b11) b19 (neg2 b14) (neg2 b23) (neg2 b94) b27 (neg2 b85) (neg2 b86) b289 b337 b444 (neg2 b18) (neg2 b58) b443
  have b367 : ¬ v 367 := u3x0 h.g22.c1997 (neg2 b79) b24
  have b319 : ¬ v 319 := u3x0 h.g18.c1625 (neg2 b79) b24
  have b16 : v 16 := u14x0 (d18140 v h) (neg2 b95) b24 (neg2 b34) (neg2 b26) (neg2 b79) (neg2 b508) b19 b339 b291 (neg2 b94) (neg2 b85) (neg2 b86) (neg2 b58)
  have b40 : ¬ v 40 := u4x3 h.g2.c242 (neg2 b6) (neg2 b16) (neg2 b35)
  have b66 : ¬ v 66 := u3x1 h.g29.c2559 (neg2 b508) b40
  have b369 : ¬ v 369 := u3x0 h.g22.c2013 (neg2 b95) b40
  have b321 : ¬ v 321 := u3x0 h.g18.c1641 (neg2 b95) b40
  have b616 : ¬ v 616 := u2x0 h.g39.c3476 b66
  have b620 : ¬ v 620 := u2x0 h.g39.c3518 b66
  have b365 : ¬ v 365 := u6x2 (d10116 v h) b24 (neg2 b86) b367 b366 b369
  have b317 : ¬ v 317 := u6x2 (d10060 v h) b24 (neg2 b86) b318 b319 b321
  have b103 : ¬ v 103 := u4x1 (d10279 v h) b365 b615 b616
  have b104 : ¬ v 104 := u4x1 (d10287 v h) b317 b620 b619
  have b292 : ¬ v 292 := u2x0 h.g16.c1416 b103
  have b340 : ¬ v 340 := u2x0 h.g20.c1788 b104
  exact u9x9 (d10521 v h) (neg2 b79) b336 (neg2 b86) b19 b340 b292 b288 b291 b339

theorem d18543 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 20 ∨ v 444 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b548 : ¬ v 548 := u3x0 h.g32.c2764 (neg2 b62) b20
  have b19 : ¬ v 19 := u5x0 (d18524 v h) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b70 : ¬ v 70 := u2x0 (d18220 v h) b5
  have b61 : ¬ v 61 := u3x1 h.g27.c2429 (neg2 b476) b27
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b579 : ¬ v 579 := u3x0 h.g35.c3092 (neg2 b377) b27
  have b575 : ¬ v 575 := u3x0 h.g34.c3051 (neg2 b377) b19
  have b547 : ¬ v 547 := u3x0 h.g31.c2754 (neg2 b377) b19
  have b208 : v 208 := u8x0 (d18537 v h) b27 b20 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b173 : ¬ v 173 := u3x0 h.g10.c908 (neg2 b94) b27
  have b291 : ¬ v 291 := u3x0 h.g16.c1413 (neg2 b94) b27
  have b339 : ¬ v 339 := u3x0 h.g20.c1785 (neg2 b94) b27
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b69 : ¬ v 69 := u2x1 (d13597 v h) b173
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b378 : v 378 := u2x1 (d17489 v h) b173
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b379 : v 379 := u3x0 (d4106 v h) b69 (neg2 b172)
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b17 : v 17 := u7x0 (d18278 v h) b19 (neg2 b86) b20 (neg2 b58) b443 b444
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b100 : ¬ v 100 := u11x0 (d6446 v h) (neg2 b94) b336 b288 b289 b337 b443 b19 (neg2 b86) b444 b27
  have b101 : ¬ v 101 := u11x1 (d13563 v h) b27 (neg2 b94) b337 b289 b443 b444 b336 b288 b19 (neg2 b86)
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b177 : v 177 := u6x3 (d9833 v h) (neg2 b58) (neg2 b57) b179 b5 b178
  have b223 : v 223 := u6x3 (d9864 v h) b80 (neg2 b73) b224 b20 b222
  have b11 : v 11 := u2x1 h.g10.c925 (neg2 b177)
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  have b29 : v 29 := u25x0 (d18538 v h) (neg2 b23) (neg2 b11) b219 b214 b289 b337 b217 b212 b443 (neg2 b379) (neg2 b86) (neg2 b68) b138 b339 b291 (neg2 b208) b547 b575 b20 b444 b19 (neg2 b18) (neg2 b6) (neg2 b9)
  have b79 : v 79 := u12x5 (d18441 v h) b27 b19 b93 (neg2 b86) (neg2 b94) (neg2 b58) b443 b5 (neg2 b29) b444 (neg2 b9)
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b508 : ¬ v 508 := u14x0 (d18542 v h) (neg2 b79) (neg2 b29) (neg2 b23) (neg2 b11) (neg2 b17) (neg2 b208) b27 b548 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b21 : v 21 := u12x5 (d13453 v h) b20 b547 b508 b443 b575 b444 b19 (neg2 b86) b507 (neg2 b62) (neg2 b75)
  have b22 : ¬ v 22 := u4x3 h.g0.c51 (neg2 b9) (neg2 b11) (neg2 b21)
  have b31 : ¬ v 31 := u4x3 h.g4.c332 (neg2 b21) (neg2 b23) (neg2 b29)
  have b580 : v 580 := u11x3 (d18136 v h) b22 b30 b548 (neg2 b94) b27 (neg2 b86) b444 b579 b547 b443
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  exact u2x2 h.g35.c3097 (neg2 b580) b65

theorem d18544 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ ¬ v 86 ∨ v 81 ∨ v 69 ∨ ¬ v 138 ∨ v 208 ∨ v 20 ∨ v 444 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b70 : ¬ v 70 := u2x0 (d18220 v h) b5
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b547 : ¬ v 547 := u3x0 h.g31.c2755 (neg2 b378) b20
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b29 : v 29 := u4x2 (d16465 v h) b208 b207 (neg2 b75)
  have b79 : v 79 := u9x1 (d18405 v h) b208 b5 (neg2 b29) b444 b69 (neg2 b18) (neg2 b6) (neg2 b9)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b100 : ¬ v 100 := u5x0 (d10322 v h) b20 b208 b207 b206
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b27 : v 27 := u7x0 (d18543 v h) b20 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b19 : ¬ v 19 := u5x0 (d18524 v h) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b2 : v 2 := u15x0 (d18242 v h) (neg2 b93) b85 (neg2 b27) b20 b208 b443 (neg2 b68) b59 b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b11 : ¬ v 11 := u10x0 (d17852 v h) (neg2 b101) (neg2 b79) (neg2 b29) (neg2 b93) (neg2 b86) b547 (neg2 b18) (neg2 b2) (neg2 b9)
  have b60 : ¬ v 60 := u3x1 h.g27.c2428 (neg2 b476) b26
  have b286 : ¬ v 286 := u3x0 h.g15.c1375 (neg2 b101) b26
  have b334 : ¬ v 334 := u3x0 h.g19.c1747 (neg2 b101) b26
  have b94 : ¬ v 94 := u3x1 h.g9.c770 (neg2 b138) b26
  have b78 : v 78 := u12x2 (d18463 v h) b85 b26 (neg2 b79) b144 b179 (neg2 b101) (neg2 b29) (neg2 b68) b5 (neg2 b18) (neg2 b9)
  have b212 : ¬ v 212 := u2x0 h.g12.c1063 b11
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b34 : v 34 := u16x10 (d18378 v h) (neg2 b138) (neg2 b3) (neg2 b78) b576 b21 b60 b81 b19 b334 b286 (neg2 b58) b444 (neg2 b18) (neg2 b6) b10
  have b7 : v 7 := u10x1 (d13556 v h) b94 b20 (neg2 b73) (neg2 b57) b80 (neg2 b18) b222 (neg2 b2) b212
  exact u4x4 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b34) (neg2 b36)

theorem d18545 (v : Nat → Prop) (h : Inputs v) : ¬ v 86 ∨ ¬ v 508 ∨ v 69 ∨ ¬ v 138 ∨ v 208 ∨ v 20 ∨ v 444 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b70 : ¬ v 70 := u2x0 (d18220 v h) b5
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b29 : v 29 := u4x2 (d16465 v h) b208 b207 (neg2 b75)
  have b79 : v 79 := u9x1 (d18405 v h) b208 b5 (neg2 b29) b444 b69 (neg2 b18) (neg2 b6) (neg2 b9)
  have b17 : v 17 := u3x2 h.g7.c617 (neg2 b68) (neg2 b79)
  have b19 : ¬ v 19 := u5x0 (d18524 v h) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b337 : ¬ v 337 := u3x0 h.g20.c1770 (neg2 b79) b19
  have b289 : ¬ v 289 := u3x0 h.g16.c1398 (neg2 b79) b19
  have b543 : ¬ v 543 := u2x0 h.g31.c2706 (neg2 b79)
  have b411 : ¬ v 411 := u2x0 h.g24.c2161 (neg2 b79)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b218 : ¬ v 218 := u2x0 h.g12.c1079 (neg2 b92)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b27 : v 27 := u7x0 (d18543 v h) b20 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b35 : v 35 := u9x2 (d17882 v h) b19 (neg2 b93) (neg2 b86) (neg2 b102) b289 b337 b444 b443
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b8 : ¬ v 8 := u4x1 h.g2.c238 (neg2 b6) (neg2 b35) (neg2 b36)
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b85 : v 85 := u12x0 (d18544 v h) (neg2 b86) b81 b69 (neg2 b138) b208 b20 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b3 : ¬ v 3 := u11x7 (d13885 v h) b80 b222 b217 (neg2 b73) (neg2 b72) b218 b20 b8 (neg2 b17) b223
  have b219 : v 219 := u6x3 (d9860 v h) b80 (neg2 b72) b218 b8 b217
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b4 : ¬ v 4 := u4x0 h.g2.c181 (neg2 b16) (neg2 b18) (neg2 b24)
  have b26 : v 26 := u13x0 (d18527 v h) b4 (neg2 b16) b608 (neg2 b63) (neg2 b85) b3 b544 (neg2 b68) b543 b411 (neg2 b101) b10
  have b25 : ¬ v 25 := u4x2 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b26)
  have b34 : ¬ v 34 := u4x2 h.g5.c428 (neg2 b26) (neg2 b27) (neg2 b35)
  have b60 : v 60 := u11x0 (d18451 v h) b608 (neg2 b101) b25 b4 b3 b544 (neg2 b85) (neg2 b27) (neg2 b58) (neg2 b6)
  exact u3x3 h.g29.c2554 (neg2 b508) (neg2 b60) b34

theorem d18546 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ ¬ v 508 ∨ v 69 ∨ ¬ v 138 ∨ v 208 ∨ v 20 ∨ v 444 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x2 (d16465 v h) b208 b207 (neg2 b75)
  have b70 : ¬ v 70 := u2x0 (d18220 v h) b5
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b100 : ¬ v 100 := u5x0 (d10322 v h) b20 b208 b207 b206
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b86 : ¬ v 86 := u11x0 (d18545 v h) (neg2 b508) b69 (neg2 b138) b208 b20 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b178 : v 178 := u6x5 (d9833 v h) (neg2 b58) (neg2 b57) b179 b177 b5
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b364 : ¬ v 364 := u3x0 h.g22.c1974 (neg2 b101) b31
  have b316 : ¬ v 316 := u3x0 h.g18.c1602 (neg2 b101) b31
  have b153 : ¬ v 153 := u2x0 h.g9.c818 b31
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b79 : v 79 := u9x1 (d18405 v h) b208 b5 (neg2 b29) b444 b69 (neg2 b18) (neg2 b6) (neg2 b9)
  have b17 : v 17 := u3x2 h.g7.c617 (neg2 b68) (neg2 b79)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b27 : v 27 := u7x0 (d18543 v h) b20 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b548 : ¬ v 548 := u3x0 h.g32.c2764 (neg2 b62) b20
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b19 : ¬ v 19 := u5x0 (d18524 v h) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b2 : v 2 := u15x0 (d18242 v h) (neg2 b93) b85 (neg2 b27) b20 b208 b443 (neg2 b68) b59 b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  have b94 : ¬ v 94 := u3x1 h.g9.c770 (neg2 b138) b26
  have b78 : v 78 := u12x2 (d18463 v h) b85 b26 (neg2 b79) b144 b179 (neg2 b101) (neg2 b29) (neg2 b68) b5 (neg2 b18) (neg2 b9)
  have b3 : v 3 := u8x0 (d18422 v h) b154 b544 b26 (neg2 b27) b153 (neg2 b68) (neg2 b6)
  have b87 : ¬ v 87 := u8x4 (d17986 v h) b23 b364 b316 b31 (neg2 b79) (neg2 b93) b575
  have b35 : v 35 := u18x0 (d18379 v h) (neg2 b3) (neg2 b78) b548 b576 b21 b81 b19 (neg2 b27) (neg2 b102) (neg2 b58) b443 b59 b5 (neg2 b29) b444 (neg2 b6) b10
  have b8 : v 8 := u9x2 (d13633 v h) b87 b94 b80 (neg2 b73) (neg2 b72) (neg2 b3) b20 (neg2 b17)
  exact u4x4 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b35) (neg2 b36)

theorem d18547 (v : Nat → Prop) (h : Inputs v) : v 24 ∨ v 32 ∨ ¬ v 79 ∨ ¬ v 93 ∨ ¬ v 102 ∨ v 20 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : ¬ v 24 := fun z => rejected (Or.inl z)
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b367 : ¬ v 367 := u3x0 h.g22.c1997 (neg2 b79) b24
  have b319 : ¬ v 319 := u3x0 h.g18.c1625 (neg2 b79) b24
  exact u7x7 (d18035 v h) b24 b319 b367 b32 b20 (neg2 b102) (neg2 b93)

theorem d18548 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 69 ∨ ¬ v 138 ∨ v 208 ∨ v 20 ∨ v 444 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b70 : ¬ v 70 := u2x0 (d18220 v h) b5
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b29 : v 29 := u4x2 (d16465 v h) b208 b207 (neg2 b75)
  have b79 : v 79 := u9x1 (d18405 v h) b208 b5 (neg2 b29) b444 b69 (neg2 b18) (neg2 b6) (neg2 b9)
  have b17 : v 17 := u3x2 h.g7.c617 (neg2 b68) (neg2 b79)
  have b543 : ¬ v 543 := u2x0 h.g31.c2706 (neg2 b79)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b100 : ¬ v 100 := u5x0 (d10322 v h) b20 b208 b207 b206
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b27 : v 27 := u7x0 (d18543 v h) b20 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b19 : ¬ v 19 := u5x0 (d18524 v h) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b86 : ¬ v 86 := u11x0 (d18545 v h) (neg2 b508) b69 (neg2 b138) b208 b20 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b178 : v 178 := u6x5 (d9833 v h) (neg2 b58) (neg2 b57) b179 b177 b5
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b153 : ¬ v 153 := u2x0 h.g9.c818 b31
  have b85 : v 85 := u11x0 (d18546 v h) (neg2 b508) b69 (neg2 b138) b208 b20 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b32 : ¬ v 32 := u4x3 h.g2.c214 (neg2 b6) (neg2 b16) (neg2 b27)
  have b24 : v 24 := u6x0 (d18547 v h) b32 (neg2 b79) (neg2 b93) (neg2 b102) b20
  have b3 : ¬ v 3 := u4x0 h.g2.c175 (neg2 b16) (neg2 b17) (neg2 b24)
  have b4 : ¬ v 4 := u4x0 h.g2.c181 (neg2 b16) (neg2 b18) (neg2 b24)
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b26 : v 26 := u8x3 (d18422 v h) b3 b154 b544 (neg2 b27) b153 (neg2 b68) (neg2 b6)
  have b25 : ¬ v 25 := u4x2 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b26)
  have b11 : ¬ v 11 := u20x0 (d18297 v h) (neg2 b26) (neg2 b13) b19 b78 b3 b31 (neg2 b85) (neg2 b27) b20 b208 (neg2 b58) b443 b59 b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b60 : v 60 := u11x0 (d18451 v h) b608 (neg2 b101) b25 b4 b3 b544 (neg2 b85) (neg2 b27) (neg2 b58) (neg2 b6)
  have b307 : ¬ v 307 := u3x0 h.g17.c1531 (neg2 b58) b11
  have b355 : ¬ v 355 := u3x0 h.g21.c1903 (neg2 b58) b11
  have b34 : v 34 := u3x2 h.g29.c2554 (neg2 b508) (neg2 b60)
  have b30 : v 30 := u11x0 (d18298 v h) (neg2 b24) (neg2 b16) b544 (neg2 b93) (neg2 b92) b355 b307 (neg2 b85) (neg2 b101) b543
  have b12 : ¬ v 12 := u4x1 h.g2.c212 (neg2 b6) (neg2 b27) (neg2 b30)
  have b38 : ¬ v 38 := u4x3 h.g5.c431 (neg2 b26) (neg2 b30) (neg2 b34)
  have b358 : ¬ v 358 := u3x0 h.g22.c1929 (neg2 b102) b38
  have b310 : ¬ v 310 := u3x0 h.g17.c1557 (neg2 b102) b38
  exact u10x10 (d14175 v h) (neg2 b92) b355 b307 b12 b310 b358 (neg2 b85) b543 b544 (neg2 b62)

theorem d18549 (v : Nat → Prop) (h : Inputs v) : v 69 ∨ ¬ v 138 ∨ v 208 ∨ v 20 ∨ v 444 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : ¬ v 69 := fun z => rejected (Or.inl z)
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b29 : v 29 := u4x2 (d16465 v h) b208 b207 (neg2 b75)
  have b507 : ¬ v 507 := u5x1 (d10324 v h) (neg2 b476) b208 b207 b206
  have b27 : v 27 := u7x0 (d18543 v h) b20 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b548 : ¬ v 548 := u3x0 h.g32.c2764 (neg2 b62) b20
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b19 : ¬ v 19 := u5x0 (d18524 v h) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b70 : ¬ v 70 := u2x0 (d18220 v h) b5
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b79 : v 79 := u9x1 (d18405 v h) b208 b5 (neg2 b29) b444 b69 (neg2 b18) (neg2 b6) (neg2 b9)
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b411 : ¬ v 411 := u2x0 h.g24.c2161 (neg2 b79)
  have b379 : v 379 := u2x0 h.g29.c2530 (neg2 b79)
  have b17 : v 17 := u3x2 h.g7.c617 (neg2 b68) (neg2 b79)
  have b508 : ¬ v 508 := u10x0 (d18548 v h) b69 (neg2 b138) b208 b20 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b21 : v 21 := u12x6 (d13630 v h) (neg2 b378) b443 b444 b548 b576 (neg2 b75) b19 b508 b507 b20 (neg2 b93)
  have b2 : ¬ v 2 := u4x0 h.g0.c38 (neg2 b9) (neg2 b18) (neg2 b21)
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b85 : v 85 := u15x2 (d18242 v h) b2 (neg2 b93) (neg2 b27) b20 b208 b443 (neg2 b68) b59 b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b60 : ¬ v 60 := u3x1 h.g27.c2428 (neg2 b476) b26
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b33 : v 33 := u7x5 (d15182 v h) b2 b508 (neg2 b379) b60 b10 b373
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b37 : ¬ v 37 := u4x3 h.g4.c340 (neg2 b17) (neg2 b21) (neg2 b33)
  have b612 : v 612 := u10x3 (d14012 v h) (neg2 b102) (neg2 b379) b508 b34 b37 b10 b411 b507 b60
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b81 : ¬ v 81 := u2x1 h.g39.c3436 (neg2 b612)
  have b32 : v 32 := u3x2 h.g28.c2433 (neg2 b476) (neg2 b66)
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b16 : ¬ v 16 := u4x1 h.g2.c214 (neg2 b6) (neg2 b27) (neg2 b32)
  exact u2x2 h.g14.c1221 (neg2 b254) b16

theorem d18550 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 13 ∨ v 79 ∨ ¬ v 508 ∨ v 394 ∨ v 390 ∨ v 393 ∨ v 389 ∨ v 192 ∨ v 194 ∨ ¬ v 27 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b394 : ¬ v 394 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b390 : ¬ v 390 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b393 : ¬ v 393 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b389 : ¬ v 389 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b377 : v 377 := u2x0 h.g26.c2277 (neg2 b78)
  have b378 : v 378 := u2x0 h.g27.c2403 (neg2 b78)
  have b59 : v 59 := u5x0 (d9716 v h) (neg2 b377) b390 b5 b389
  have b7 : v 7 := u5x4 (d9719 v h) (neg2 b62) (neg2 b378) b393 b394
  have b25 : v 25 := u3x2 h.g27.c2427 (neg2 b476) (neg2 b59)
  have b33 : v 33 := u3x2 h.g29.c2553 (neg2 b508) (neg2 b59)
  have b39 : ¬ v 39 := u4x3 h.g1.c105 (neg2 b7) (neg2 b13) (neg2 b36)
  have b35 : ¬ v 35 := u4x3 h.g5.c422 (neg2 b25) (neg2 b27) (neg2 b33)
  have b193 : ¬ v 193 := u2x0 h.g11.c970 b39
  exact u6x6 (d9844 v h) b79 (neg2 b75) b193 b194 b35 b192

theorem d18551 (v : Nat → Prop) (h : Inputs v) : ¬ v 152 ∨ v 81 ∨ v 386 ∨ v 375 ∨ v 385 ∨ v 374 ∨ ¬ v 69 ∨ v 223 ∨ v 253 ∨ ¬ v 27 ∨ v 20 ∨ ¬ v 18 ∨ ¬ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b152 : v 152 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inl z))
  have b386 : ¬ v 386 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b385 : ¬ v 385 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b223 : ¬ v 223 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b85 : v 85 := u2x1 h.g9.c813 (neg2 b152)
  have b87 : ¬ v 87 := u2x1 h.g9.c814 (neg2 b152)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b32 : ¬ v 32 := u4x3 h.g2.c214 (neg2 b6) (neg2 b16) (neg2 b27)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b2 : v 2 := u5x4 (d9714 v h) b59 (neg2 b376) b385 b386
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  exact u5x5 (d10308 v h) b15 (neg2 b382) b374 b375 b373

theorem d18552 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ v 152 ∨ ¬ v 508 ∨ v 394 ∨ v 390 ∨ v 386 ∨ v 375 ∨ v 393 ∨ v 389 ∨ v 385 ∨ v 374 ∨ v 192 ∨ ¬ v 376 ∨ v 177 ∨ v 154 ∨ v 194 ∨ v 179 ∨ ¬ v 29 ∨ ¬ v 27 ∨ v 5 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b394 : ¬ v 394 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b390 : ¬ v 390 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b386 : ¬ v 386 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b393 : ¬ v 393 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b389 : ¬ v 389 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b385 : ¬ v 385 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b177 : ¬ v 177 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b178 : v 178 := u6x5 (d9832 v h) b79 (neg2 b57) b179 b177 b5
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b153 : ¬ v 153 := u2x0 h.g9.c818 b31
  have b78 : ¬ v 78 := u12x0 (d18550 v h) (neg2 b13) b79 (neg2 b508) b394 b390 b393 b389 b192 b194 (neg2 b27) b5
  have b26 : v 26 := u6x5 (d9817 v h) b78 (neg2 b74) b154 b153 b152
  have b2 : ¬ v 2 := u4x0 h.g0.c66 (neg2 b9) (neg2 b26) (neg2 b29)
  have b373 : v 373 := u5x4 (d10307 v h) (neg2 b376) b2 b374 b375
  have b59 : v 59 := u5x0 (d9714 v h) (neg2 b376) b385 b386 b2
  have b7 : v 7 := u3x2 h.g23.c2051 (neg2 b373) (neg2 b62)
  have b25 : v 25 := u3x2 h.g27.c2427 (neg2 b476) (neg2 b59)
  have b33 : v 33 := u3x2 h.g29.c2553 (neg2 b508) (neg2 b59)
  have b39 : ¬ v 39 := u4x3 h.g1.c105 (neg2 b7) (neg2 b13) (neg2 b36)
  have b35 : ¬ v 35 := u4x3 h.g5.c422 (neg2 b25) (neg2 b27) (neg2 b33)
  have b193 : ¬ v 193 := u2x0 h.g11.c970 b39
  exact u6x6 (d9844 v h) b79 (neg2 b75) b193 b194 b35 b192

theorem d18553 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 138 ∨ v 208 ∨ v 20 ∨ v 444 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b69 : v 69 := u9x0 (d18549 v h) (neg2 b138) b208 b20 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b19 : ¬ v 19 := u5x0 (d18524 v h) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b323 : ¬ v 323 := u7x0 (d12003 v h) b576 b444 b17 b575 b19 (neg2 b93)
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b275 : ¬ v 275 := u6x0 (d12004 v h) b576 b444 b17 b19 (neg2 b93)
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  have b339 : ¬ v 339 := u4x0 (d11567 v h) (neg2 b138) (neg2 b173) (neg2 b18)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b100 : ¬ v 100 := u5x0 (d10322 v h) b20 b208 b207 b206
  have b194 : ¬ v 194 := u2x0 h.g11.c971 b100
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b29 : v 29 := u4x2 (d16465 v h) b208 b207 (neg2 b75)
  have b27 : v 27 := u7x0 (d18543 v h) b20 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b152 : ¬ v 152 := u14x0 (d18551 v h) b81 b386 b375 b385 b374 (neg2 b69) b223 b253 (neg2 b27) b20 (neg2 b18) (neg2 b6) b10
  have b79 : v 79 := u21x0 (d18552 v h) b152 (neg2 b508) b394 b390 b386 b375 b393 b389 b385 b374 b192 (neg2 b376) b177 b154 b194 b179 (neg2 b29) (neg2 b27) b5 (neg2 b9)
  have b377 : v 377 := u2x0 h.g26.c2278 (neg2 b79)
  have b35 : v 35 := u11x1 (d14102 v h) (neg2 b79) b339 b291 b19 b443 (neg2 b102) b444 (neg2 b62) b5 (neg2 b84)
  have b59 : v 59 := u5x0 (d9716 v h) (neg2 b377) b390 b5 b389
  have b25 : v 25 := u3x2 h.g27.c2427 (neg2 b476) (neg2 b59)
  have b33 : v 33 := u3x2 h.g29.c2553 (neg2 b508) (neg2 b59)
  exact u4x4 h.g5.c422 (neg2 b25) (neg2 b27) (neg2 b33) (neg2 b35)

theorem d18554 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ v 152 ∨ v 411 ∨ ¬ v 7 ∨ ¬ v 59 ∨ v 539 ∨ v 26 ∨ v 508 ∨ v 192 ∨ v 58 ∨ v 17 ∨ v 60 ∨ ¬ v 84 ∨ v 123 ∨ v 339 ∨ ¬ v 102 ∨ v 154 ∨ v 194 ∨ v 179 ∨ ¬ v 29 ∨ v 507 ∨ ¬ v 27 ∨ v 19 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inl z))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b37 : ¬ v 37 := u4x3 h.g1.c103 (neg2 b7) (neg2 b9) (neg2 b36)
  have b25 : v 25 := u3x2 h.g27.c2427 (neg2 b476) (neg2 b59)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b178 : v 178 := u6x5 (d9832 v h) b79 (neg2 b57) b179 b177 b5
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b39 : ¬ v 39 := u4x3 h.g1.c105 (neg2 b7) (neg2 b13) (neg2 b36)
  have b153 : ¬ v 153 := u2x0 h.g9.c818 b31
  have b193 : ¬ v 193 := u2x0 h.g11.c970 b39
  have b78 : v 78 := u6x0 (d9817 v h) (neg2 b74) b154 b153 b152 b26
  have b35 : v 35 := u6x4 (d9844 v h) b79 (neg2 b75) b193 b194 b192
  have b379 : v 379 := u2x0 h.g29.c2529 (neg2 b78)
  have b33 : ¬ v 33 := u4x2 h.g5.c422 (neg2 b25) (neg2 b27) (neg2 b35)
  have b612 : ¬ v 612 := u3x0 h.g39.c3437 (neg2 b59) b33
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b34 : v 34 := u10x4 (d14012 v h) (neg2 b102) (neg2 b379) b508 b612 b37 b10 b411 b507 b60
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b22 : ¬ v 22 := u4x1 h.g4.c347 (neg2 b18) (neg2 b34) (neg2 b38)
  have b11 : ¬ v 11 := u4x1 h.g1.c104 (neg2 b7) (neg2 b36) (neg2 b38)
  exact u11x11 (d11999 v h) b22 b539 b11 b5 b58 b17 b575 b19 (neg2 b84) b339 (neg2 b59)

theorem d18555 (v : Nat → Prop) (h : Inputs v) : ¬ v 138 ∨ v 208 ∨ v 20 ∨ v 444 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b100 : ¬ v 100 := u5x0 (d10322 v h) b20 b208 b207 b206
  have b194 : ¬ v 194 := u2x0 h.g11.c971 b100
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b29 : v 29 := u4x2 (d16465 v h) b208 b207 (neg2 b75)
  have b507 : ¬ v 507 := u5x1 (d10324 v h) (neg2 b476) b208 b207 b206
  have b27 : v 27 := u7x0 (d18543 v h) b20 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b19 : ¬ v 19 := u5x0 (d18524 v h) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b339 : ¬ v 339 := u4x0 (d11567 v h) (neg2 b138) (neg2 b173) (neg2 b18)
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b69 : v 69 := u9x0 (d18549 v h) (neg2 b138) b208 b20 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b275 : ¬ v 275 := u6x0 (d12004 v h) b576 b444 b17 b19 (neg2 b93)
  have b58 : ¬ v 58 := u6x4 (d18236 v h) b17 b19 (neg2 b93) b576 b444
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b323 : ¬ v 323 := u7x0 (d12003 v h) b576 b444 b17 b575 b19 (neg2 b93)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b508 : ¬ v 508 := u9x0 (d18553 v h) (neg2 b138) b208 b20 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b21 : v 21 := u9x1 (d13753 v h) b575 b508 b576 b19 b443 b444 b507 (neg2 b93)
  have b2 : ¬ v 2 := u4x0 h.g0.c38 (neg2 b9) (neg2 b18) (neg2 b21)
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b539 : ¬ v 539 := u3x0 h.g30.c2671 (neg2 b376) b2
  have b373 : v 373 := u5x4 (d10307 v h) (neg2 b376) b2 b374 b375
  have b59 : v 59 := u5x0 (d9714 v h) (neg2 b376) b385 b386 b2
  have b7 : v 7 := u3x2 h.g23.c2051 (neg2 b373) (neg2 b62)
  have b25 : v 25 := u3x2 h.g27.c2427 (neg2 b476) (neg2 b59)
  have b37 : ¬ v 37 := u4x3 h.g1.c103 (neg2 b7) (neg2 b9) (neg2 b36)
  have b3 : ¬ v 3 := u4x0 h.g2.c198 (neg2 b6) (neg2 b25) (neg2 b27)
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b152 : ¬ v 152 := u2x0 h.g9.c813 b85
  have b79 : v 79 := u26x0 (d18554 v h) b152 b411 (neg2 b7) (neg2 b59) b539 b26 b508 b192 b58 b17 b60 (neg2 b84) b123 b339 (neg2 b102) b154 b194 b179 (neg2 b29) b507 (neg2 b27) b19 b5 (neg2 b18) (neg2 b9)
  have b379 : v 379 := u2x0 h.g29.c2530 (neg2 b79)
  have b35 : v 35 := u11x1 (d14102 v h) (neg2 b79) b339 b291 b19 b443 (neg2 b102) b444 (neg2 b62) b5 (neg2 b84)
  have b33 : ¬ v 33 := u4x2 h.g5.c422 (neg2 b25) (neg2 b27) (neg2 b35)
  have b612 : ¬ v 612 := u3x0 h.g39.c3437 (neg2 b59) b33
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b34 : v 34 := u10x4 (d14012 v h) (neg2 b102) (neg2 b379) b508 b612 b37 b10 b411 b507 b60
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b22 : ¬ v 22 := u4x1 h.g4.c347 (neg2 b18) (neg2 b34) (neg2 b38)
  have b11 : ¬ v 11 := u4x1 h.g1.c104 (neg2 b7) (neg2 b36) (neg2 b38)
  exact u11x11 (d11999 v h) b22 b539 b11 b5 b58 b17 b575 b19 (neg2 b84) b339 (neg2 b59)

theorem d18556 (v : Nat → Prop) (h : Inputs v) : ¬ v 93 ∨ ¬ v 86 ∨ ¬ v 2 ∨ ¬ v 58 ∨ v 547 ∨ v 575 ∨ ¬ v 79 ∨ v 179 ∨ ¬ v 101 ∨ ¬ v 29 ∨ v 576 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b11 : ¬ v 11 := u10x0 (d17852 v h) (neg2 b101) (neg2 b79) (neg2 b29) (neg2 b93) (neg2 b86) b547 (neg2 b18) (neg2 b2) (neg2 b9)
  have b177 : ¬ v 177 := u2x0 h.g10.c925 b11
  have b178 : v 178 := u6x5 (d9833 v h) (neg2 b58) (neg2 b57) b179 b177 b5
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  have b316 : ¬ v 316 := u3x0 h.g18.c1602 (neg2 b101) b31
  have b364 : ¬ v 364 := u3x0 h.g22.c1974 (neg2 b101) b31
  have b313 : ¬ v 313 := u3x0 h.g18.c1579 (neg2 b79) b23
  have b361 : ¬ v 361 := u3x0 h.g22.c1951 (neg2 b79) b23
  exact u9x9 (d18032 v h) (neg2 b86) b23 b364 b316 b361 b313 b576 (neg2 b93) b575

theorem d18557 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ v 307 ∨ v 355 ∨ v 30 ∨ ¬ v 172 ∨ ¬ v 86 ∨ v 283 ∨ v 331 ∨ ¬ v 35 ∨ v 1 ∨ ¬ v 3 ∨ ¬ v 78 ∨ v 152 ∨ v 26 ∨ ¬ v 508 ∨ ¬ v 17 ∨ v 563 ∨ ¬ v 381 ∨ ¬ v 58 ∨ v 59 ∨ v 208 ∨ ¬ v 27 ∨ v 20 ∨ v 5 ∨ ¬ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b307 : ¬ v 307 := fun z => rejected (Or.inr (Or.inl z))
  have b355 : ¬ v 355 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b563 : ¬ v 563 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b381 : v 381 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b360 : ¬ v 360 := u1x0 (d17301 v h) 
  have b306 : ¬ v 306 := u1x0 (d17290 v h) 
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b310 : ¬ v 310 := u3x0 h.g17.c1556 (neg2 b101) b30
  have b358 : ¬ v 358 := u3x0 h.g21.c1928 (neg2 b101) b30
  have b64 : ¬ v 64 := u5x0 (d14115 v h) (neg2 b27) (neg2 b35) (neg2 b508) (neg2 b476)
  have b564 : ¬ v 564 := u2x0 h.g33.c2924 b64
  have b65 : ¬ v 65 := u5x0 (d14191 v h) (neg2 b27) (neg2 b508) (neg2 b35) (neg2 b476)
  have b8 : ¬ v 8 := u4x1 h.g2.c238 (neg2 b6) (neg2 b35) (neg2 b36)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b280 : ¬ v 280 := u3x0 h.g15.c1330 (neg2 b101) b25
  have b33 : ¬ v 33 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b35)
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b612 : ¬ v 612 := u3x0 (d13544 v h) (neg2 b508) (neg2 b476)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b29 : v 29 := u4x2 (d16465 v h) b208 b207 (neg2 b75)
  have b548 : ¬ v 548 := u3x0 h.g32.c2764 (neg2 b62) b20
  have b313 : ¬ v 313 := u3x0 h.g18.c1577 (neg2 b58) b13
  have b361 : ¬ v 361 := u3x0 h.g22.c1949 (neg2 b58) b13
  have b31 : v 31 := u15x6 (d18279 v h) b13 b283 b331 (neg2 b17) b608 b8 b25 (neg2 b3) b30 b26 b152 b20 (neg2 b101) (neg2 b58)
  have b14 : ¬ v 14 := u4x1 h.g2.c213 (neg2 b6) (neg2 b27) (neg2 b31)
  have b39 : ¬ v 39 := u4x3 h.g5.c437 (neg2 b27) (neg2 b31) (neg2 b35)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b364 : ¬ v 364 := u3x0 h.g22.c1975 (neg2 b102) b39
  have b311 : ¬ v 311 := u8x0 (d18266 v h) b33 b39 b612 b13 (neg2 b102) (neg2 b381) b59
  have b223 : v 223 := u23x0 (d18264 v h) b8 b1 (neg2 b17) (neg2 b508) b253 b218 b361 b313 (neg2 b31) b280 b25 (neg2 b3) (neg2 b78) (neg2 b172) (neg2 b27) b20 b243 (neg2 b58) b59 b5 (neg2 b29) b10
  have b359 : v 359 := u10x3 (d18082 v h) b65 b307 b355 b311 b310 b358 b548 (neg2 b86) (neg2 b58)
  have b94 : v 94 := u2x1 h.g12.c1092 (neg2 b223)
  have b90 : v 90 := u5x0 (d10105 v h) b364 (neg2 b359) b361 b360
  have b305 : ¬ v 305 := u6x3 (d10043 v h) b30 (neg2 b94) b310 b307 b306
  exact u4x4 (d10175 v h) b305 (neg2 b90) b564 b563

theorem d18558 (v : Nat → Prop) (h : Inputs v) : ¬ v 86 ∨ ¬ v 35 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 78 ∨ v 152 ∨ v 26 ∨ ¬ v 508 ∨ ¬ v 17 ∨ ¬ v 58 ∨ v 547 ∨ v 575 ∨ ¬ v 79 ∨ v 59 ∨ v 208 ∨ ¬ v 27 ∨ v 20 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b312 : ¬ v 312 := u1x0 (d17291 v h) 
  have b360 : ¬ v 360 := u1x0 (d17301 v h) 
  have b65 : ¬ v 65 := u5x0 (d14191 v h) (neg2 b27) (neg2 b508) (neg2 b35) (neg2 b476)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b563 : ¬ v 563 := u2x0 h.g33.c2912 (neg2 b79)
  have b381 : v 381 := u2x0 h.g33.c2953 (neg2 b79)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b100 : ¬ v 100 := u5x0 (d10322 v h) b20 b208 b207 b206
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x2 (d16465 v h) b208 b207 (neg2 b75)
  have b548 : ¬ v 548 := u3x0 h.g32.c2764 (neg2 b62) b20
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b93 : ¬ v 93 := u14x0 (d18556 v h) (neg2 b86) (neg2 b2) (neg2 b58) b547 b575 (neg2 b79) b179 (neg2 b101) (neg2 b29) b576 b5 (neg2 b18) (neg2 b9)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b177 : v 177 := u6x3 (d9833 v h) (neg2 b58) (neg2 b57) b179 b5 b178
  have b11 : v 11 := u2x1 h.g10.c925 (neg2 b177)
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b22 : ¬ v 22 := u4x3 h.g0.c39 (neg2 b2) (neg2 b11) (neg2 b18)
  have b358 : ¬ v 358 := u3x0 h.g21.c1928 (neg2 b101) b30
  have b310 : ¬ v 310 := u3x0 h.g17.c1556 (neg2 b101) b30
  have b355 : ¬ v 355 := u3x0 h.g21.c1905 (neg2 b79) b22
  have b307 : ¬ v 307 := u3x0 h.g17.c1533 (neg2 b79) b22
  have b13 : v 13 := u26x0 (d18557 v h) b307 b355 b30 (neg2 b172) (neg2 b86) b283 b331 (neg2 b35) b1 (neg2 b3) (neg2 b78) b152 b26 (neg2 b508) (neg2 b17) b563 (neg2 b381) (neg2 b58) b59 b208 (neg2 b27) b20 b5 (neg2 b6) b10
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  have b316 : ¬ v 316 := u3x0 h.g18.c1602 (neg2 b101) b31
  have b364 : ¬ v 364 := u3x0 h.g22.c1974 (neg2 b101) b31
  have b313 : ¬ v 313 := u3x0 h.g18.c1579 (neg2 b79) b23
  have b361 : ¬ v 361 := u3x0 h.g22.c1951 (neg2 b79) b23
  have b311 : ¬ v 311 := u6x5 (d10053 v h) b23 (neg2 b86) b316 b312 b313
  have b359 : ¬ v 359 := u6x3 (d10110 v h) b23 (neg2 b86) b364 b361 b360
  exact u10x10 (d18082 v h) b65 b307 b355 b359 b311 b310 b358 b548 (neg2 b86) (neg2 b58)

theorem d18559 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ v 26 ∨ ¬ v 508 ∨ v 69 ∨ v 208 ∨ v 20 ∨ v 444 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b312 : ¬ v 312 := u1x0 (d17291 v h) 
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b612 : ¬ v 612 := u3x0 (d13544 v h) (neg2 b508) (neg2 b476)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b70 : ¬ v 70 := u2x0 (d18220 v h) b5
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b29 : v 29 := u4x2 (d16465 v h) b208 b207 (neg2 b75)
  have b79 : v 79 := u9x1 (d18405 v h) b208 b5 (neg2 b29) b444 b69 (neg2 b18) (neg2 b6) (neg2 b9)
  have b17 : v 17 := u3x2 h.g7.c617 (neg2 b68) (neg2 b79)
  have b559 : ¬ v 559 := u2x0 h.g33.c2870 (neg2 b79)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b547 : ¬ v 547 := u3x0 h.g31.c2755 (neg2 b378) b20
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b138 : ¬ v 138 := u8x0 (d18555 v h) b208 b20 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b100 : ¬ v 100 := u5x0 (d10322 v h) b20 b208 b207 b206
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b27 : v 27 := u7x0 (d18543 v h) b20 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b548 : ¬ v 548 := u3x0 h.g32.c2764 (neg2 b62) b20
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b19 : ¬ v 19 := u5x0 (d18524 v h) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b152 : ¬ v 152 := u2x0 h.g9.c813 b85
  have b78 : v 78 := u12x2 (d18463 v h) b85 b26 (neg2 b79) b144 b179 (neg2 b101) (neg2 b29) (neg2 b68) b5 (neg2 b18) (neg2 b9)
  have b2 : v 2 := u4x0 (d15548 v h) b137 (neg2 b58) b138
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b35 : v 35 := u18x0 (d18379 v h) (neg2 b3) (neg2 b78) b548 b576 b21 b81 b19 (neg2 b27) (neg2 b102) (neg2 b58) b443 b59 b5 (neg2 b29) b444 (neg2 b6) b10
  have b8 : ¬ v 8 := u4x1 h.g2.c238 (neg2 b6) (neg2 b35) (neg2 b36)
  have b64 : ¬ v 64 := u5x0 (d14115 v h) (neg2 b27) (neg2 b35) (neg2 b508) (neg2 b476)
  have b560 : ¬ v 560 := u2x0 h.g33.c2882 b64
  have b86 : ¬ v 86 := u21x0 (d18558 v h) (neg2 b35) (neg2 b3) (neg2 b2) (neg2 b78) b152 b26 (neg2 b508) (neg2 b17) (neg2 b58) b547 b575 (neg2 b79) b59 b208 (neg2 b27) b20 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b178 : v 178 := u6x5 (d9833 v h) (neg2 b58) (neg2 b57) b179 b177 b5
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  have b316 : ¬ v 316 := u3x0 h.g18.c1602 (neg2 b101) b31
  have b364 : ¬ v 364 := u3x0 h.g22.c1974 (neg2 b101) b31
  have b313 : ¬ v 313 := u3x0 h.g18.c1579 (neg2 b79) b23
  have b87 : ¬ v 87 := u8x4 (d17986 v h) b23 b364 b316 b31 (neg2 b79) (neg2 b93) b575
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b94 : v 94 := u9x1 (d13633 v h) b87 b8 b80 (neg2 b73) (neg2 b72) (neg2 b3) b20 (neg2 b17)
  have b218 : v 218 := u11x5 (d13885 v h) b80 b222 b217 (neg2 b73) (neg2 b72) b20 (neg2 b3) b8 (neg2 b17) b223
  have b311 : v 311 := u9x0 (d18258 v h) (neg2 b94) b608 b25 b31 (neg2 b93) b576 (neg2 b101) (neg2 b58)
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b30 : v 30 := u8x5 (d18091 v h) (neg2 b311) b31 b313 b316 b608 (neg2 b101) (neg2 b58)
  have b89 : v 89 := u5x0 (d10049 v h) b316 b312 b313 (neg2 b311)
  have b39 : ¬ v 39 := u4x3 h.g2.c241 (neg2 b6) (neg2 b14) (neg2 b35)
  have b38 : ¬ v 38 := u4x3 h.g5.c436 (neg2 b27) (neg2 b30) (neg2 b35)
  have b353 : v 353 := u4x0 (d10167 v h) (neg2 b89) b559 b560
  have b614 : v 614 := u5x2 (d10277 v h) b39 (neg2 b311) b612 (neg2 b102)
  exact u3x3 h.g39.c3458 (neg2 b614) (neg2 b353) b38

theorem d18560 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 35 ∨ ¬ v 93 ∨ ¬ v 85 ∨ ¬ v 58 ∨ ¬ v 102 ∨ ¬ v 29 ∨ ¬ v 27 ∨ v 576 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b13 : ¬ v 13 := u4x1 h.g0.c80 (neg2 b9) (neg2 b29) (neg2 b31)
  have b14 : ¬ v 14 := u4x1 h.g2.c213 (neg2 b6) (neg2 b27) (neg2 b31)
  have b39 : ¬ v 39 := u4x3 h.g5.c437 (neg2 b27) (neg2 b31) (neg2 b35)
  have b364 : ¬ v 364 := u3x0 h.g22.c1975 (neg2 b102) b39
  have b316 : ¬ v 316 := u3x0 h.g18.c1603 (neg2 b102) b39
  exact u8x8 (d18060 v h) b13 b364 b316 b576 (neg2 b85) b14 (neg2 b93) (neg2 b58)

theorem d18561 (v : Nat → Prop) (h : Inputs v) : ¬ v 93 ∨ ¬ v 86 ∨ ¬ v 85 ∨ v 26 ∨ v 544 ∨ v 69 ∨ v 208 ∨ v 20 ∨ v 444 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b70 : ¬ v 70 := u2x0 (d18220 v h) b5
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b29 : v 29 := u4x2 (d16465 v h) b208 b207 (neg2 b75)
  have b79 : v 79 := u9x1 (d18405 v h) b208 b5 (neg2 b29) b444 b69 (neg2 b18) (neg2 b6) (neg2 b9)
  have b17 : v 17 := u3x2 h.g7.c617 (neg2 b68) (neg2 b79)
  have b19 : ¬ v 19 := u5x0 (d18524 v h) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b337 : ¬ v 337 := u3x0 h.g20.c1770 (neg2 b79) b19
  have b289 : ¬ v 289 := u3x0 h.g16.c1398 (neg2 b79) b19
  have b411 : ¬ v 411 := u2x0 h.g24.c2161 (neg2 b79)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b547 : ¬ v 547 := u3x0 h.g31.c2755 (neg2 b378) b20
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b100 : ¬ v 100 := u5x0 (d10322 v h) b20 b208 b207 b206
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b27 : v 27 := u7x0 (d18543 v h) b20 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b2 : ¬ v 2 := u14x2 (d18556 v h) (neg2 b93) (neg2 b86) (neg2 b58) b547 b575 (neg2 b79) b179 (neg2 b101) (neg2 b29) b576 b5 (neg2 b18) (neg2 b9)
  have b35 : v 35 := u9x2 (d17882 v h) b19 (neg2 b93) (neg2 b86) (neg2 b102) b289 b337 b444 b443
  have b283 : ¬ v 283 := u3x0 h.g15.c1351 (neg2 b58) b2
  have b331 : ¬ v 331 := u3x0 h.g19.c1723 (neg2 b58) b2
  have b8 : ¬ v 8 := u4x1 h.g2.c238 (neg2 b6) (neg2 b35) (neg2 b36)
  have b31 : ¬ v 31 := u11x0 (d18560 v h) (neg2 b35) (neg2 b93) (neg2 b85) (neg2 b58) (neg2 b102) (neg2 b29) (neg2 b27) b576 (neg2 b6) (neg2 b9)
  have b153 : ¬ v 153 := u2x0 h.g9.c818 b31
  have b3 : v 3 := u8x0 (d18422 v h) b154 b544 b26 (neg2 b27) b153 (neg2 b68) (neg2 b6)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b94 : v 94 := u10x0 (d13491 v h) b8 (neg2 b73) (neg2 b72) b80 b20 (neg2 b3) b217 (neg2 b17) b222
  exact u8x8 (d18108 v h) b26 b4 (neg2 b94) (neg2 b101) (neg2 b85) b331 b283 b411

theorem d18562 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 222 ∨ ¬ v 85 ∨ v 26 ∨ ¬ v 508 ∨ v 543 ∨ v 411 ∨ ¬ v 68 ∨ ¬ v 101 ∨ ¬ v 27 ∨ v 20 ∨ ¬ v 18 ∨ ¬ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b153 : v 153 := u8x5 (d18422 v h) b3 b154 b544 b26 (neg2 b27) (neg2 b68) (neg2 b6)
  have b94 : ¬ v 94 := u2x1 h.g9.c817 (neg2 b153)
  have b92 : v 92 := u2x1 h.g9.c816 (neg2 b153)
  have b223 : ¬ v 223 := u2x0 h.g12.c1092 b94
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b4 : ¬ v 4 := u4x0 h.g2.c181 (neg2 b16) (neg2 b18) (neg2 b24)
  exact u13x13 (d18527 v h) b26 b4 (neg2 b16) b608 (neg2 b63) (neg2 b85) b3 b544 (neg2 b68) b543 b411 (neg2 b101) b10

theorem d18563 (v : Nat → Prop) (h : Inputs v) : ¬ v 86 ∨ v 26 ∨ ¬ v 508 ∨ v 69 ∨ v 208 ∨ v 20 ∨ v 444 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b85 : v 85 := u11x0 (d18559 v h) b26 (neg2 b508) b69 b208 b20 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b70 : ¬ v 70 := u2x0 (d18220 v h) b5
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b29 : v 29 := u4x2 (d16465 v h) b208 b207 (neg2 b75)
  have b79 : v 79 := u9x1 (d18405 v h) b208 b5 (neg2 b29) b444 b69 (neg2 b18) (neg2 b6) (neg2 b9)
  have b17 : v 17 := u3x2 h.g7.c617 (neg2 b68) (neg2 b79)
  have b19 : ¬ v 19 := u5x0 (d18524 v h) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b337 : ¬ v 337 := u3x0 h.g20.c1770 (neg2 b79) b19
  have b289 : ¬ v 289 := u3x0 h.g16.c1398 (neg2 b79) b19
  have b543 : ¬ v 543 := u2x0 h.g31.c2706 (neg2 b79)
  have b411 : ¬ v 411 := u2x0 h.g24.c2161 (neg2 b79)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b100 : ¬ v 100 := u5x0 (d10322 v h) b20 b208 b207 b206
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b27 : v 27 := u7x0 (d18543 v h) b20 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b93 : ¬ v 93 := u13x0 (d18561 v h) (neg2 b86) (neg2 b85) b26 b544 b69 b208 b20 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b177 : v 177 := u6x3 (d9833 v h) (neg2 b58) (neg2 b57) b179 b5 b178
  have b11 : v 11 := u2x1 h.g10.c925 (neg2 b177)
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b152 : ¬ v 152 := u2x0 h.g9.c815 b30
  have b3 : v 3 := u14x0 (d18562 v h) b222 (neg2 b85) b26 (neg2 b508) b543 b411 (neg2 b68) (neg2 b101) (neg2 b27) b20 (neg2 b18) (neg2 b6) b10
  have b78 : ¬ v 78 := u16x3 (d18316 v h) (neg2 b86) b26 b19 (neg2 b3) (neg2 b85) b20 b208 b289 b337 b443 (neg2 b68) b444 (neg2 b18) (neg2 b6) b10
  have b153 : v 153 := u6x3 (d9817 v h) b78 (neg2 b74) b154 b152 b26
  have b94 : ¬ v 94 := u2x1 h.g9.c817 (neg2 b153)
  have b92 : v 92 := u2x1 h.g9.c816 (neg2 b153)
  have b253 : v 253 := u10x4 (d18289 v h) b94 (neg2 b3) (neg2 b17) b222 b252 b217 b20 (neg2 b68) b10
  exact u2x2 h.g14.c1217 (neg2 b253) (neg2 b92)

theorem d18564 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 3 ∨ v 153 ∨ v 339 ∨ v 291 ∨ ¬ v 173 ∨ ¬ v 85 ∨ v 26 ∨ v 81 ∨ ¬ v 17 ∨ v 337 ∨ v 289 ∨ v 411 ∨ v 443 ∨ ¬ v 68 ∨ v 208 ∨ v 20 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b94 : v 94 := u20x1 (d18317 v h) b35 (neg2 b17) b339 b291 (neg2 b173) b26 (neg2 b3) b153 b252 b217 b20 b208 b289 b337 b443 (neg2 b68) b444 (neg2 b18) (neg2 b9)
  have b21 : v 21 := u15x6 (d18305 v h) b35 b81 (neg2 b17) b339 b291 (neg2 b173) (neg2 b3) b252 (neg2 b102) b289 b337 b443 b444 b10
  have b2 : ¬ v 2 := u4x0 h.g0.c38 (neg2 b9) (neg2 b18) (neg2 b21)
  have b283 : ¬ v 283 := u3x0 h.g15.c1351 (neg2 b58) b2
  have b331 : ¬ v 331 := u3x0 h.g19.c1723 (neg2 b58) b2
  exact u8x8 (d18108 v h) b26 b4 (neg2 b94) (neg2 b101) (neg2 b85) b331 b283 b411

theorem d18565 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ v 8 ∨ v 4 ∨ ¬ v 3 ∨ ¬ v 85 ∨ v 26 ∨ ¬ v 17 ∨ v 411 ∨ ¬ v 58 ∨ v 138 ∨ ¬ v 101 ∨ v 20 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b283 : ¬ v 283 := u3x0 h.g15.c1351 (neg2 b58) b2
  have b331 : ¬ v 331 := u3x0 h.g19.c1723 (neg2 b58) b2
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b94 : ¬ v 94 := u8x2 (d18108 v h) b26 b4 (neg2 b101) (neg2 b85) b331 b283 b411
  exact u9x9 (d13633 v h) b87 b94 b8 b80 (neg2 b73) (neg2 b72) (neg2 b3) b20 (neg2 b17)

theorem d18566 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ ¬ v 508 ∨ v 69 ∨ v 208 ∨ v 20 ∨ v 444 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b312 : ¬ v 312 := u1x0 (d17291 v h) 
  have b282 : ¬ v 282 := u1x0 (d17285 v h) 
  have b330 : ¬ v 330 := u1x0 (d17295 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b76 : v 76 := u1x0 (d17277 v h) 
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b70 : ¬ v 70 := u2x0 (d18220 v h) b5
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b29 : v 29 := u4x2 (d16465 v h) b208 b207 (neg2 b75)
  have b79 : v 79 := u9x1 (d18405 v h) b208 b5 (neg2 b29) b444 b69 (neg2 b18) (neg2 b6) (neg2 b9)
  have b17 : v 17 := u3x2 h.g7.c617 (neg2 b68) (neg2 b79)
  have b19 : ¬ v 19 := u5x0 (d18524 v h) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b337 : ¬ v 337 := u3x0 h.g20.c1770 (neg2 b79) b19
  have b289 : ¬ v 289 := u3x0 h.g16.c1398 (neg2 b79) b19
  have b559 : ¬ v 559 := u2x0 h.g33.c2870 (neg2 b79)
  have b411 : ¬ v 411 := u2x0 h.g24.c2161 (neg2 b79)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b138 : ¬ v 138 := u8x0 (d18555 v h) b208 b20 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b164 : ¬ v 164 := u2x0 h.g9.c847 b99
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b100 : ¬ v 100 := u5x0 (d10322 v h) b20 b208 b207 b206
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b27 : v 27 := u7x0 (d18543 v h) b20 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b85 : v 85 := u11x0 (d18559 v h) b26 (neg2 b508) b69 b208 b20 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b86 : ¬ v 86 := u11x0 (d18563 v h) b26 (neg2 b508) b69 b208 b20 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b178 : v 178 := u6x5 (d9833 v h) (neg2 b58) (neg2 b57) b179 b177 b5
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b153 : ¬ v 153 := u2x0 h.g9.c818 b31
  have b316 : ¬ v 316 := u3x0 h.g18.c1602 (neg2 b101) b31
  have b364 : ¬ v 364 := u3x0 h.g22.c1974 (neg2 b101) b31
  have b3 : v 3 := u8x0 (d18422 v h) b154 b544 b26 (neg2 b27) b153 (neg2 b68) (neg2 b6)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b35 : v 35 := u20x0 (d18564 v h) (neg2 b3) b153 b339 b291 (neg2 b173) (neg2 b85) b26 b81 (neg2 b17) b337 b289 b411 b443 (neg2 b68) b208 b20 b444 (neg2 b18) (neg2 b9)
  have b8 : ¬ v 8 := u4x1 h.g2.c238 (neg2 b6) (neg2 b35) (neg2 b36)
  have b64 : ¬ v 64 := u5x0 (d14115 v h) (neg2 b27) (neg2 b35) (neg2 b508) (neg2 b476)
  have b560 : ¬ v 560 := u2x0 h.g33.c2882 b64
  have b2 : v 2 := u12x0 (d18565 v h) b8 b4 (neg2 b3) (neg2 b85) b26 (neg2 b17) b411 (neg2 b58) b138 (neg2 b101) b20
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  have b313 : ¬ v 313 := u3x0 h.g18.c1579 (neg2 b79) b23
  have b87 : ¬ v 87 := u8x4 (d17986 v h) b23 b364 b316 b31 (neg2 b79) (neg2 b93) b575
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b94 : v 94 := u9x1 (d13633 v h) b87 b8 b80 (neg2 b73) (neg2 b72) (neg2 b3) b20 (neg2 b17)
  have b218 : v 218 := u11x5 (d13885 v h) b80 b222 b217 (neg2 b73) (neg2 b72) b20 (neg2 b3) b8 (neg2 b17) b223
  have b311 : v 311 := u9x0 (d18258 v h) (neg2 b94) b608 b25 b31 (neg2 b93) b576 (neg2 b101) (neg2 b58)
  have b285 : ¬ v 285 := u3x0 h.g15.c1368 (neg2 b94) b26
  have b333 : ¬ v 333 := u3x0 h.g19.c1740 (neg2 b94) b26
  have b92 : ¬ v 92 := u2x1 h.g12.c1079 (neg2 b218)
  have b445 : ¬ v 445 := u3x0 h.g26.c2314 (neg2 b311) b23
  have b89 : v 89 := u5x0 (d10049 v h) b316 b312 b313 (neg2 b311)
  have b78 : ¬ v 78 := u9x1 (d14246 v h) (neg2 b101) b26 b4 (neg2 b85) b333 b285 b330 b282
  have b163 : ¬ v 163 := u2x0 h.g9.c844 b92
  have b34 : v 34 := u9x3 (d14553 v h) b78 (neg2 b35) b26 b154 b159 (neg2 b27) (neg2 b62) b92
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b162 : ¬ v 162 := u2x0 h.g9.c842 (neg2 b89)
  have b43 : v 43 := u5x0 (d10171 v h) (neg2 b335) (neg2 b89) b559 b560
  have b42 : v 42 := u6x4 (d9824 v h) b78 (neg2 b76) b163 b162 b164
  exact u4x4 h.g6.c512 (neg2 b34) (neg2 b35) (neg2 b42) (neg2 b43)

theorem d18567 (v : Nat → Prop) (h : Inputs v) : ¬ v 86 ∨ v 35 ∨ v 3 ∨ ¬ v 85 ∨ v 25 ∨ v 81 ∨ v 337 ∨ v 289 ∨ ¬ v 377 ∨ ¬ v 58 ∨ v 443 ∨ v 59 ∨ ¬ v 102 ∨ v 179 ∨ ¬ v 29 ∨ v 208 ∨ ¬ v 27 ∨ v 444 ∨ v 19 ∨ v 5 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b93 : ¬ v 93 := u9x1 (d17882 v h) b19 b35 (neg2 b86) (neg2 b102) b289 b337 b444 b443
  have b30 : v 30 := u20x3 (d18292 v h) b35 b81 b25 (neg2 b86) b19 b3 (neg2 b85) (neg2 b27) b208 b289 b337 (neg2 b377) b443 b59 b5 (neg2 b29) b444 (neg2 b6) b10
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b11 : ¬ v 11 := u4x1 h.g0.c79 (neg2 b9) (neg2 b29) (neg2 b30)
  have b177 : v 177 := u6x3 (d9833 v h) (neg2 b58) (neg2 b57) b179 b5 b178
  exact u2x2 h.g10.c925 (neg2 b177) b11

theorem d18568 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 85 ∨ ¬ v 26 ∨ ¬ v 508 ∨ v 69 ∨ ¬ v 102 ∨ v 179 ∨ ¬ v 101 ∨ ¬ v 29 ∨ v 208 ∨ ¬ v 27 ∨ v 444 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b70 : ¬ v 70 := u2x0 (d18220 v h) b5
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b79 : v 79 := u9x1 (d18405 v h) b208 b5 (neg2 b29) b444 b69 (neg2 b18) (neg2 b6) (neg2 b9)
  have b17 : v 17 := u3x2 h.g7.c617 (neg2 b68) (neg2 b79)
  have b25 : ¬ v 25 := u4x2 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b26)
  have b4 : ¬ v 4 := u4x0 h.g2.c204 (neg2 b6) (neg2 b26) (neg2 b27)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b19 : ¬ v 19 := u5x0 (d18524 v h) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b337 : ¬ v 337 := u3x0 h.g20.c1770 (neg2 b79) b19
  have b289 : ¬ v 289 := u3x0 h.g16.c1398 (neg2 b79) b19
  have b543 : ¬ v 543 := u2x0 h.g31.c2706 (neg2 b79)
  have b377 : v 377 := u2x0 h.g26.c2278 (neg2 b79)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b60 : v 60 := u11x0 (d18451 v h) b608 (neg2 b101) b25 b4 b3 b544 (neg2 b85) (neg2 b27) (neg2 b58) (neg2 b6)
  have b34 : v 34 := u3x2 h.g29.c2554 (neg2 b508) (neg2 b60)
  have b35 : ¬ v 35 := u4x3 h.g5.c428 (neg2 b26) (neg2 b27) (neg2 b34)
  have b86 : ¬ v 86 := u22x0 (d18567 v h) b35 b3 (neg2 b85) b25 b81 b337 b289 (neg2 b377) (neg2 b58) b443 b59 (neg2 b102) b179 (neg2 b29) b208 (neg2 b27) b444 b19 b5 (neg2 b6) (neg2 b9)
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b30 : v 30 := u21x6 (d18296 v h) b35 b81 b25 b339 b291 (neg2 b173) b3 (neg2 b85) (neg2 b27) b208 b289 b337 (neg2 b377) b443 b59 b5 (neg2 b29) b444 (neg2 b6) b10
  have b22 : ¬ v 22 := u4x1 h.g3.c319 (neg2 b18) (neg2 b26) (neg2 b30)
  have b38 : ¬ v 38 := u4x3 h.g5.c431 (neg2 b26) (neg2 b30) (neg2 b34)
  have b358 : ¬ v 358 := u3x0 h.g22.c1929 (neg2 b102) b38
  have b310 : ¬ v 310 := u3x0 h.g17.c1557 (neg2 b102) b38
  exact u8x8 (d17987 v h) b22 b544 b310 b358 (neg2 b79) (neg2 b93) (neg2 b85) b543

theorem d18569 (v : Nat → Prop) (h : Inputs v) : ¬ v 86 ∨ ¬ v 3 ∨ ¬ v 85 ∨ v 331 ∨ v 283 ∨ v 21 ∨ ¬ v 26 ∨ v 337 ∨ v 289 ∨ ¬ v 58 ∨ v 443 ∨ ¬ v 102 ∨ ¬ v 27 ∨ v 20 ∨ v 444 ∨ v 19 ∨ ¬ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b4 : ¬ v 4 := u4x0 h.g2.c204 (neg2 b6) (neg2 b26) (neg2 b27)
  have b78 : v 78 := u19x6 (d18304 v h) (neg2 b86) b331 b283 b21 (neg2 b26) b19 (neg2 b3) (neg2 b85) (neg2 b27) b20 (neg2 b102) b289 b337 (neg2 b58) b443 b444 (neg2 b6) b10
  exact u18x18 (d18319 v h) (neg2 b86) b331 b4 b21 (neg2 b26) b19 (neg2 b78) (neg2 b3) (neg2 b85) (neg2 b27) b20 (neg2 b102) b289 b337 (neg2 b58) b443 b444 b10

theorem d18570 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 69 ∨ v 208 ∨ v 20 ∨ v 444 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b70 : ¬ v 70 := u2x0 (d18220 v h) b5
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b29 : v 29 := u4x2 (d16465 v h) b208 b207 (neg2 b75)
  have b79 : v 79 := u9x1 (d18405 v h) b208 b5 (neg2 b29) b444 b69 (neg2 b18) (neg2 b6) (neg2 b9)
  have b17 : v 17 := u3x2 h.g7.c617 (neg2 b68) (neg2 b79)
  have b19 : ¬ v 19 := u5x0 (d18524 v h) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b337 : ¬ v 337 := u3x0 h.g20.c1770 (neg2 b79) b19
  have b289 : ¬ v 289 := u3x0 h.g16.c1398 (neg2 b79) b19
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b138 : ¬ v 138 := u8x0 (d18555 v h) b208 b20 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b100 : ¬ v 100 := u5x0 (d10322 v h) b20 b208 b207 b206
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b27 : v 27 := u7x0 (d18543 v h) b20 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b612 : ¬ v 612 := u3x0 (d13544 v h) (neg2 b508) (neg2 b476)
  have b26 : v 26 := u10x0 (d18566 v h) (neg2 b508) b69 b208 b20 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b21 : ¬ v 21 := u4x1 h.g3.c318 (neg2 b18) (neg2 b26) (neg2 b29)
  have b2 : ¬ v 2 := u4x0 h.g0.c66 (neg2 b9) (neg2 b26) (neg2 b29)
  have b4 : ¬ v 4 := u4x0 h.g2.c204 (neg2 b6) (neg2 b26) (neg2 b27)
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b283 : ¬ v 283 := u3x0 h.g15.c1351 (neg2 b58) b2
  have b331 : ¬ v 331 := u3x0 h.g19.c1723 (neg2 b58) b2
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b3 : v 3 := u16x0 (d18568 v h) (neg2 b85) (neg2 b26) (neg2 b508) b69 (neg2 b102) b179 (neg2 b101) (neg2 b29) b208 (neg2 b27) b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b86 : ¬ v 86 := u18x0 (d18569 v h) (neg2 b3) (neg2 b85) b331 b283 b21 (neg2 b26) b337 b289 (neg2 b58) b443 (neg2 b102) (neg2 b27) b20 b444 b19 (neg2 b6) b10
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b35 : v 35 := u15x0 (d18305 v h) b81 (neg2 b17) b339 b291 (neg2 b173) b21 (neg2 b3) b252 (neg2 b102) b289 b337 b443 b444 b10
  have b8 : ¬ v 8 := u4x1 h.g2.c238 (neg2 b6) (neg2 b35) (neg2 b36)
  have b34 : ¬ v 34 := u4x2 h.g5.c428 (neg2 b26) (neg2 b27) (neg2 b35)
  have b16 : v 16 := u8x0 (d18329 v h) b612 (neg2 b85) b4 b8 b34 (neg2 b102) (neg2 b58)
  have b32 : ¬ v 32 := u4x3 h.g2.c214 (neg2 b6) (neg2 b16) (neg2 b27)
  have b24 : ¬ v 24 := u4x3 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b17)
  exact u6x6 (d18547 v h) b24 b32 (neg2 b79) (neg2 b93) (neg2 b102) b20

theorem d18571 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ v 26 ∨ v 69 ∨ v 208 ∨ v 20 ∨ v 444 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b508 : ¬ v 508 := u9x0 (d18570 v h) b69 b208 b20 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b70 : ¬ v 70 := u2x0 (d18220 v h) b5
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b29 : v 29 := u4x2 (d16465 v h) b208 b207 (neg2 b75)
  have b79 : v 79 := u9x1 (d18405 v h) b208 b5 (neg2 b29) b444 b69 (neg2 b18) (neg2 b6) (neg2 b9)
  have b17 : v 17 := u3x2 h.g7.c617 (neg2 b68) (neg2 b79)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b138 : ¬ v 138 := u8x0 (d18555 v h) b208 b20 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b100 : ¬ v 100 := u5x0 (d10322 v h) b20 b208 b207 b206
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b27 : v 27 := u7x0 (d18543 v h) b20 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b548 : ¬ v 548 := u3x0 h.g32.c2764 (neg2 b62) b20
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b19 : ¬ v 19 := u5x0 (d18524 v h) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b78 : v 78 := u12x2 (d18463 v h) b85 b26 (neg2 b79) b144 b179 (neg2 b101) (neg2 b29) (neg2 b68) b5 (neg2 b18) (neg2 b9)
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  have b2 : v 2 := u4x0 (d15548 v h) b137 (neg2 b58) b138
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b81 : ¬ v 81 := u5x0 (d9041 v h) (neg2 b68) (neg2 b136) (neg2 b17) (neg2 b18)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b33 : v 33 := u7x0 (d17801 v h) b5 b508 b444 b21 (neg2 b58) b443
  have b35 : v 35 := u18x0 (d18379 v h) (neg2 b3) (neg2 b78) b548 b576 b21 b81 b19 (neg2 b27) (neg2 b102) (neg2 b58) b443 b59 b5 (neg2 b29) b444 (neg2 b6) b10
  exact u4x4 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33) (neg2 b35)

theorem d18572 (v : Nat → Prop) (h : Inputs v) : ¬ v 86 ∨ v 34 ∨ v 78 ∨ v 3 ∨ ¬ v 85 ∨ v 26 ∨ v 508 ∨ ¬ v 17 ∨ v 337 ∨ v 289 ∨ ¬ v 379 ∨ v 411 ∨ ¬ v 377 ∨ ¬ v 58 ∨ v 547 ∨ v 575 ∨ v 443 ∨ v 59 ∨ v 208 ∨ ¬ v 27 ∨ v 20 ∨ v 444 ∨ v 19 ∨ v 5 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b60 : ¬ v 60 := u3x1 h.g27.c2428 (neg2 b476) b26
  have b33 : v 33 := u6x5 (d15407 v h) b3 b508 (neg2 b58) b60 b10
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b100 : ¬ v 100 := u5x0 (d10322 v h) b20 b208 b207 b206
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b29 : v 29 := u4x2 (d16465 v h) b208 b207 (neg2 b75)
  have b507 : ¬ v 507 := u5x1 (d10324 v h) (neg2 b476) b208 b207 b206
  have b21 : v 21 := u12x5 (d13453 v h) b20 b547 b508 b443 b575 b444 b19 (neg2 b86) b507 (neg2 b62) (neg2 b75)
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b37 : ¬ v 37 := u4x3 h.g4.c340 (neg2 b17) (neg2 b21) (neg2 b33)
  have b612 : v 612 := u10x3 (d14012 v h) (neg2 b102) (neg2 b379) b508 b34 b37 b10 b411 b507 b60
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b81 : ¬ v 81 := u2x1 h.g39.c3436 (neg2 b612)
  have b32 : v 32 := u3x2 h.g28.c2433 (neg2 b476) (neg2 b66)
  have b35 : v 35 := u22x1 (d18567 v h) (neg2 b86) b3 (neg2 b85) b25 b81 b337 b289 (neg2 b377) (neg2 b58) b443 b59 (neg2 b102) b179 (neg2 b29) b208 (neg2 b27) b444 b19 b5 (neg2 b6) (neg2 b9)
  have b16 : ¬ v 16 := u4x1 h.g2.c214 (neg2 b6) (neg2 b27) (neg2 b32)
  have b8 : ¬ v 8 := u4x1 h.g2.c238 (neg2 b6) (neg2 b35) (neg2 b36)
  have b92 : v 92 := u9x8 (d14553 v h) b78 (neg2 b35) b26 b34 b154 b159 (neg2 b27) (neg2 b62)
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b218 : ¬ v 218 := u2x0 h.g12.c1079 (neg2 b92)
  exact u6x6 (d9860 v h) b80 (neg2 b72) b218 b219 b8 b217

theorem d18573 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 26 ∨ v 69 ∨ v 208 ∨ v 20 ∨ v 444 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b85 : v 85 := u10x0 (d18571 v h) b26 b69 b208 b20 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b60 : ¬ v 60 := u3x1 h.g27.c2428 (neg2 b476) b26
  have b508 : ¬ v 508 := u9x0 (d18570 v h) b69 b208 b20 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b70 : ¬ v 70 := u2x0 (d18220 v h) b5
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b29 : v 29 := u4x2 (d16465 v h) b208 b207 (neg2 b75)
  have b79 : v 79 := u9x1 (d18405 v h) b208 b5 (neg2 b29) b444 b69 (neg2 b18) (neg2 b6) (neg2 b9)
  have b17 : v 17 := u3x2 h.g7.c617 (neg2 b68) (neg2 b79)
  have b19 : ¬ v 19 := u5x0 (d18524 v h) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b337 : ¬ v 337 := u3x0 h.g20.c1770 (neg2 b79) b19
  have b289 : ¬ v 289 := u3x0 h.g16.c1398 (neg2 b79) b19
  have b379 : v 379 := u2x0 h.g29.c2530 (neg2 b79)
  have b411 : ¬ v 411 := u2x0 h.g24.c2161 (neg2 b79)
  have b377 : v 377 := u2x0 h.g26.c2278 (neg2 b79)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b547 : ¬ v 547 := u3x0 h.g31.c2755 (neg2 b378) b20
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b138 : ¬ v 138 := u8x0 (d18555 v h) b208 b20 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b507 : ¬ v 507 := u5x1 (d10324 v h) (neg2 b476) b208 b207 b206
  have b27 : v 27 := u7x0 (d18543 v h) b20 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b33 : v 33 := u6x5 (d15407 v h) b3 b508 (neg2 b58) b60 b10
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b137 : v 137 := u4x1 (d10378 v h) (neg2 b62) b136 b138
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b86 : ¬ v 86 := u26x0 (d18572 v h) b34 b78 b3 (neg2 b85) b26 b508 (neg2 b17) b337 b289 (neg2 b379) b411 (neg2 b377) (neg2 b58) b547 b575 b443 b59 b208 (neg2 b27) b20 b444 b19 b5 (neg2 b6) (neg2 b9)
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b21 : v 21 := u9x1 (d13753 v h) b575 b508 b576 b19 b443 b444 b507 (neg2 b93)
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b37 : ¬ v 37 := u4x3 h.g4.c340 (neg2 b17) (neg2 b21) (neg2 b33)
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b612 : v 612 := u10x3 (d14012 v h) (neg2 b102) (neg2 b379) b508 b34 b37 b10 b411 b507 b60
  have b32 : ¬ v 32 := u4x3 h.g4.c333 (neg2 b21) (neg2 b24) (neg2 b29)
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  exact u3x3 h.g28.c2433 (neg2 b476) (neg2 b66) b32

theorem d18574 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 69 ∨ v 208 ∨ v 20 ∨ v 444 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b508 : ¬ v 508 := u9x0 (d18570 v h) b69 b208 b20 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b70 : ¬ v 70 := u2x0 (d18220 v h) b5
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b29 : v 29 := u4x2 (d16465 v h) b208 b207 (neg2 b75)
  have b79 : v 79 := u9x1 (d18405 v h) b208 b5 (neg2 b29) b444 b69 (neg2 b18) (neg2 b6) (neg2 b9)
  have b17 : v 17 := u3x2 h.g7.c617 (neg2 b68) (neg2 b79)
  have b379 : v 379 := u2x0 h.g29.c2530 (neg2 b79)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b507 : ¬ v 507 := u5x1 (d10324 v h) (neg2 b476) b208 b207 b206
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b60 : ¬ v 60 := u3x1 h.g27.c2428 (neg2 b476) b26
  have b85 : v 85 := u10x0 (d18571 v h) b26 b69 b208 b20 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b3 : v 3 := u10x0 (d18573 v h) b26 b69 b208 b20 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b8 : v 8 := u9x0 (d15039 v h) b10 (neg2 b379) b508 b4 (neg2 b62) b507 (neg2 b85) b60
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b21 : v 21 := u7x4 (d17801 v h) b33 b5 b508 b444 (neg2 b58) b443
  have b2 : v 2 := u7x0 (d15182 v h) b508 (neg2 b379) b60 b10 b33 b373
  exact u4x4 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18) (neg2 b21)

theorem d18575 (v : Nat → Prop) (h : Inputs v) : v 69 ∨ v 208 ∨ v 20 ∨ v 444 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : ¬ v 69 := fun z => rejected (Or.inl z)
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b29 : v 29 := u4x2 (d16465 v h) b208 b207 (neg2 b75)
  have b507 : ¬ v 507 := u5x1 (d10324 v h) (neg2 b476) b208 b207 b206
  have b548 : ¬ v 548 := u3x0 h.g32.c2764 (neg2 b62) b20
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b19 : ¬ v 19 := u5x0 (d18524 v h) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b70 : ¬ v 70 := u2x0 (d18220 v h) b5
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b547 : ¬ v 547 := u3x0 h.g31.c2755 (neg2 b378) b20
  have b508 : ¬ v 508 := u9x0 (d18570 v h) b69 b208 b20 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b26 : v 26 := u9x0 (d18574 v h) b69 b208 b20 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b21 : ¬ v 21 := u4x1 h.g3.c318 (neg2 b18) (neg2 b26) (neg2 b29)
  have b93 : ¬ v 93 := u12x11 (d13630 v h) (neg2 b378) b443 b444 b548 b576 (neg2 b75) b21 b19 b508 b507 b20
  have b86 : ¬ v 86 := u12x8 (d13453 v h) b20 b547 b508 b443 b575 b21 b444 b19 b507 (neg2 b62) (neg2 b75)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  exact u3x3 (d10334 v h) (neg2 b75) b172 b173

theorem d18576 (v : Nat → Prop) (h : Inputs v) : v 208 ∨ v 20 ∨ v 444 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : ¬ v 208 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b27 : v 27 := u7x0 (d18543 v h) b20 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b19 : ¬ v 19 := u5x0 (d18524 v h) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b507 : ¬ v 507 := u5x1 (d10324 v h) (neg2 b476) b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b138 : ¬ v 138 := u8x0 (d18555 v h) b208 b20 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b69 : v 69 := u8x0 (d18575 v h) b208 b20 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b275 : ¬ v 275 := u6x0 (d12004 v h) b576 b444 b17 b19 (neg2 b93)
  have b58 : ¬ v 58 := u6x4 (d18236 v h) b17 b19 (neg2 b93) b576 b444
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b323 : ¬ v 323 := u7x0 (d12003 v h) b576 b444 b17 b575 b19 (neg2 b93)
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b508 : v 508 := u9x2 (d13753 v h) b575 b21 b576 b19 b443 b444 b507 (neg2 b93)
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b377 : ¬ v 377 := u5x1 (d9716 v h) b59 b390 b5 b389
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b35 : v 35 := u3x2 h.g29.c2555 (neg2 b508) (neg2 b61)
  have b33 : ¬ v 33 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b35)
  exact u10x10 (d14242 v h) b58 b119 b25 (neg2 b27) b124 (neg2 b35) (neg2 b75) (neg2 b74) b33 b91

theorem d18577 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ v 38 ∨ v 33 ∨ ¬ v 35 ∨ ¬ v 102 ∨ ¬ v 508 ∨ ¬ v 58 ∨ v 59 ∨ ¬ v 94 ∨ ¬ v 27 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b360 : ¬ v 360 := u1x0 (d17301 v h) 
  have b64 : ¬ v 64 := u5x0 (d14115 v h) (neg2 b27) (neg2 b35) (neg2 b508) (neg2 b476)
  have b564 : ¬ v 564 := u2x0 h.g33.c2924 b64
  have b28 : ¬ v 28 := u4x1 h.g5.c434 (neg2 b27) (neg2 b35) (neg2 b36)
  have b580 : ¬ v 580 := u3x0 h.g35.c3102 (neg2 b62) b28
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u3x2 h.g27.c2430 (neg2 b476) (neg2 b63)
  have b612 : ¬ v 612 := u3x0 (d13544 v h) (neg2 b508) (neg2 b476)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b563 : ¬ v 563 := u2x0 h.g33.c2910 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b13 : ¬ v 13 := u4x1 h.g0.c80 (neg2 b9) (neg2 b29) (neg2 b31)
  have b39 : ¬ v 39 := u4x3 h.g5.c437 (neg2 b27) (neg2 b31) (neg2 b35)
  have b361 : ¬ v 361 := u3x0 h.g22.c1949 (neg2 b58) b13
  have b364 : ¬ v 364 := u3x0 h.g22.c1975 (neg2 b102) b39
  have b311 : ¬ v 311 := u8x0 (d18266 v h) b33 b39 b612 b13 (neg2 b102) (neg2 b381) b59
  have b582 : v 582 := u5x1 (d10207 v h) b311 b579 (neg2 b94) b580
  have b359 : v 359 := u2x1 h.g35.c3114 (neg2 b582)
  have b614 : ¬ v 614 := u3x0 h.g39.c3459 (neg2 b359) b39
  have b90 : v 90 := u5x0 (d10105 v h) b364 (neg2 b359) b361 b360
  have b305 : ¬ v 305 := u5x1 (d10272 v h) b38 b614 b612 (neg2 b102)
  exact u4x4 (d10175 v h) b305 (neg2 b90) b564 b563

theorem d18578 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 101 ∨ ¬ v 35 ∨ ¬ v 102 ∨ ¬ v 3 ∨ ¬ v 78 ∨ ¬ v 2 ∨ v 152 ∨ v 26 ∨ ¬ v 508 ∨ ¬ v 17 ∨ ¬ v 58 ∨ v 547 ∨ ¬ v 86 ∨ v 59 ∨ ¬ v 94 ∨ ¬ v 27 ∨ v 20 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b279 : ¬ v 279 := u3x0 h.g15.c1323 (neg2 b94) b25
  have b33 : ¬ v 33 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b35)
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b327 : ¬ v 327 := u3x0 h.g19.c1695 (neg2 b94) b25
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b87 : ¬ v 87 := u8x0 (d17730 v h) b327 b279 b280 b25 b328 b1 (neg2 b58)
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b8 : ¬ v 8 := u4x1 h.g2.c238 (neg2 b6) (neg2 b35) (neg2 b36)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u3x2 h.g27.c2430 (neg2 b476) (neg2 b63)
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b548 : ¬ v 548 := u3x0 h.g32.c2764 (neg2 b62) b20
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b358 : ¬ v 358 := u3x0 h.g21.c1928 (neg2 b101) b30
  have b310 : ¬ v 310 := u3x0 h.g17.c1556 (neg2 b101) b30
  have b12 : v 12 := u9x0 (d18424 v h) b310 b358 b30 (neg2 b78) b548 (neg2 b86) (neg2 b94) b547
  have b38 : ¬ v 38 := u4x3 h.g2.c240 (neg2 b6) (neg2 b12) (neg2 b35)
  have b31 : ¬ v 31 := u11x0 (d18577 v h) b38 b33 (neg2 b35) (neg2 b102) (neg2 b508) (neg2 b58) b59 (neg2 b94) (neg2 b27) (neg2 b9)
  have b13 : v 13 := u15x0 (d18279 v h) b283 b331 (neg2 b17) b608 b8 b31 b25 (neg2 b3) b30 b26 b152 b20 (neg2 b101) (neg2 b58)
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  have b14 : ¬ v 14 := u4x3 h.g0.c26 (neg2 b11) (neg2 b13) (neg2 b12)
  have b223 : ¬ v 223 := u2x0 h.g12.c1094 b23
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  exact u11x11 (d13885 v h) b80 b222 b217 (neg2 b73) (neg2 b72) b218 b20 (neg2 b3) b8 (neg2 b17) b223

theorem d18579 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ ¬ v 35 ∨ ¬ v 102 ∨ ¬ v 3 ∨ ¬ v 78 ∨ ¬ v 2 ∨ v 152 ∨ v 26 ∨ ¬ v 508 ∨ ¬ v 17 ∨ ¬ v 58 ∨ v 547 ∨ ¬ v 86 ∨ v 59 ∨ v 178 ∨ ¬ v 94 ∨ ¬ v 27 ∨ v 20 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b178 : ¬ v 178 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b33 : ¬ v 33 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b35)
  have b8 : ¬ v 8 := u4x1 h.g2.c238 (neg2 b6) (neg2 b35) (neg2 b36)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u3x2 h.g27.c2430 (neg2 b476) (neg2 b63)
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b548 : ¬ v 548 := u3x0 h.g32.c2764 (neg2 b62) b20
  have b11 : ¬ v 11 := u21x0 (d18578 v h) (neg2 b101) (neg2 b35) (neg2 b102) (neg2 b3) (neg2 b78) (neg2 b2) b152 b26 (neg2 b508) (neg2 b17) (neg2 b58) b547 (neg2 b86) b59 (neg2 b94) (neg2 b27) b20 (neg2 b18) (neg2 b6) (neg2 b9)
  have b177 : ¬ v 177 := u2x0 h.g10.c925 b11
  have b179 : v 179 := u6x2 (d9833 v h) (neg2 b58) (neg2 b57) b177 b5 b178
  have b100 : v 100 := u2x1 h.g10.c929 (neg2 b179)
  have b224 : ¬ v 224 := u2x0 h.g12.c1096 (neg2 b100)
  have b243 : v 243 := u5x2 (d10006 v h) (neg2 b100) b21 b242 b241
  have b223 : v 223 := u6x3 (d9864 v h) b80 (neg2 b73) b224 b20 b222
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  have b30 : ¬ v 30 := u10x0 (d18446 v h) (neg2 b95) (neg2 b35) (neg2 b102) (neg2 b27) b548 (neg2 b86) (neg2 b58) (neg2 b29) (neg2 b9)
  have b13 : ¬ v 13 := u4x1 h.g0.c40 (neg2 b2) (neg2 b18) (neg2 b23)
  have b358 : ¬ v 358 := u3x0 h.g21.c1928 (neg2 b101) b30
  have b310 : ¬ v 310 := u3x0 h.g17.c1556 (neg2 b101) b30
  have b31 : v 31 := u15x6 (d18279 v h) b13 b283 b331 (neg2 b17) b608 b8 b25 (neg2 b3) b30 b26 b152 b20 (neg2 b101) (neg2 b58)
  have b12 : v 12 := u9x0 (d18424 v h) b310 b358 b30 (neg2 b78) b548 (neg2 b86) (neg2 b94) b547
  have b38 : v 38 := u11x1 (d18577 v h) (neg2 b31) b33 (neg2 b35) (neg2 b102) (neg2 b508) (neg2 b58) b59 (neg2 b94) (neg2 b27) (neg2 b9)
  exact u4x4 h.g2.c240 (neg2 b6) (neg2 b12) (neg2 b35) (neg2 b38)

theorem d18580 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ v 85 ∨ v 26 ∨ ¬ v 508 ∨ v 20 ∨ v 444 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b208 : v 208 := u7x0 (d18576 v h) b20 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u7x0 (d18543 v h) b20 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b70 : ¬ v 70 := u2x0 (d18220 v h) b5
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b69 : ¬ v 69 := u2x1 (d13597 v h) b173
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b279 : ¬ v 279 := u3x0 h.g15.c1323 (neg2 b94) b25
  have b327 : ¬ v 327 := u3x0 h.g19.c1695 (neg2 b94) b25
  have b378 : v 378 := u2x1 (d17489 v h) b173
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b19 : ¬ v 19 := u5x0 (d18524 v h) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b17 : v 17 := u7x0 (d18278 v h) b19 (neg2 b86) b20 (neg2 b58) b443 b444
  have b2 : v 2 := u4x0 (d15548 v h) b137 (neg2 b58) b138
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b152 : ¬ v 152 := u2x0 h.g9.c813 b85
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u3x2 h.g27.c2430 (neg2 b476) (neg2 b63)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b547 : ¬ v 547 := u3x0 h.g31.c2755 (neg2 b378) b20
  have b377 : v 377 := u3x0 (d4092 v h) b69 (neg2 b172)
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b548 : ¬ v 548 := u3x0 h.g32.c2764 (neg2 b62) b20
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b35 : v 35 := u20x0 (d18276 v h) b81 b19 (neg2 b3) b21 (neg2 b78) (neg2 b172) (neg2 b27) b548 (neg2 b102) b289 b337 (neg2 b377) b443 b59 b5 (neg2 b29) b444 (neg2 b6) b10
  have b8 : ¬ v 8 := u4x1 h.g2.c238 (neg2 b6) (neg2 b35) (neg2 b36)
  have b33 : ¬ v 33 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b35)
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b87 : ¬ v 87 := u8x0 (d17730 v h) b327 b279 b280 b25 b328 b1 (neg2 b58)
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b101 : ¬ v 101 := u22x0 (d18579 v h) (neg2 b35) (neg2 b102) (neg2 b3) (neg2 b78) (neg2 b2) b152 b26 (neg2 b508) (neg2 b17) (neg2 b58) b547 (neg2 b86) b59 b178 (neg2 b94) (neg2 b27) b20 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b218 : v 218 := u6x2 (d9860 v h) b80 (neg2 b72) b219 b8 b217
  have b223 : v 223 := u6x3 (d9864 v h) b80 (neg2 b73) b224 b20 b222
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  exact u4x4 h.g2.c174 (neg2 b3) (neg2 b14) (neg2 b17) (neg2 b23)

theorem d18581 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ v 33 ∨ ¬ v 88 ∨ v 283 ∨ v 331 ∨ v 279 ∨ v 327 ∨ v 25 ∨ v 325 ∨ v 277 ∨ ¬ v 2 ∨ v 333 ∨ v 285 ∨ v 26 ∨ v 411 ∨ ¬ v 378 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b279 : ¬ v 279 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b327 : ¬ v 327 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b325 : ¬ v 325 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b277 : ¬ v 277 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b285 : ¬ v 285 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b324 : ¬ v 324 := u1x0 (d17294 v h) 
  have b276 : ¬ v 276 := u1x0 (d17284 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b328 : ¬ v 328 := u3x0 h.g19.c1702 (neg2 b101) b25
  have b280 : ¬ v 280 := u3x0 h.g15.c1330 (neg2 b101) b25
  have b34 : v 34 := u9x3 (d18432 v h) (neg2 b101) b283 b331 (neg2 b88) b333 b285 b26 b411
  have b323 : ¬ v 323 := u7x6 (d10066 v h) b33 (neg2 b88) b328 b325 b324 b327
  have b275 : ¬ v 275 := u7x6 (d10012 v h) b33 (neg2 b88) b280 b277 b276 b279
  have b7 : ¬ v 7 := u4x1 h.g1.c93 (neg2 b2) (neg2 b34) (neg2 b36)
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  exact u5x5 (d9719 v h) (neg2 b62) (neg2 b378) b393 b394 b7

theorem d18583 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ v 319 ∨ v 367 ∨ ¬ v 87 ∨ v 25 ∨ v 1 ∨ ¬ v 58 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b319 : ¬ v 319 := fun z => rejected (Or.inr (Or.inl z))
  have b367 : ¬ v 367 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b318 : ¬ v 318 := u1x0 (d17292 v h) 
  have b366 : ¬ v 366 := u1x0 (d17302 v h) 
  have b279 : ¬ v 279 := u3x0 h.g15.c1323 (neg2 b94) b25
  have b327 : ¬ v 327 := u3x0 h.g19.c1695 (neg2 b94) b25
  have b619 : ¬ v 619 := u2x0 h.g39.c3504 (neg2 b58)
  have b615 : ¬ v 615 := u2x0 h.g39.c3462 (neg2 b58)
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b321 : ¬ v 321 := u3x0 h.g18.c1640 (neg2 b94) b32
  have b369 : ¬ v 369 := u3x0 h.g22.c2012 (neg2 b94) b32
  have b317 : ¬ v 317 := u6x2 (d10058 v h) b32 (neg2 b87) b318 b319 b321
  have b365 : ¬ v 365 := u6x2 (d10114 v h) b32 (neg2 b87) b367 b366 b369
  have b616 : ¬ v 616 := u2x0 h.g39.c3476 b66
  have b620 : ¬ v 620 := u2x0 h.g39.c3518 b66
  have b104 : ¬ v 104 := u4x1 (d10287 v h) b317 b620 b619
  have b103 : ¬ v 103 := u4x1 (d10279 v h) b365 b615 b616
  have b328 : ¬ v 328 := u2x0 h.g19.c1698 b104
  have b280 : ¬ v 280 := u2x0 h.g15.c1326 b103
  exact u8x8 (d17730 v h) (neg2 b87) b327 b279 b280 b25 b328 b1 (neg2 b58)

theorem d18584 (v : Nat → Prop) (h : Inputs v) : v 16 ∨ ¬ v 87 ∨ v 33 ∨ ¬ v 35 ∨ ¬ v 88 ∨ ¬ v 95 ∨ v 25 ∨ v 1 ∨ ¬ v 78 ∨ ¬ v 508 ∨ ¬ v 58 ∨ ¬ v 94 ∨ ¬ v 27 := by
  apply Classical.byContradiction
  intro rejected
  have b16 : ¬ v 16 := fun z => rejected (Or.inl z)
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b366 : ¬ v 366 := u1x0 (d17302 v h) 
  have b318 : ¬ v 318 := u1x0 (d17292 v h) 
  have b619 : ¬ v 619 := u2x0 h.g39.c3504 (neg2 b58)
  have b615 : ¬ v 615 := u2x0 h.g39.c3462 (neg2 b58)
  have b367 : ¬ v 367 := u3x0 h.g22.c1996 (neg2 b78) b16
  have b319 : ¬ v 319 := u3x0 h.g18.c1624 (neg2 b78) b16
  have b32 : v 32 := u8x0 (d18583 v h) b319 b367 (neg2 b87) b25 b1 (neg2 b58) (neg2 b94)
  have b40 : ¬ v 40 := u4x3 h.g5.c438 (neg2 b27) (neg2 b32) (neg2 b35)
  have b66 : ¬ v 66 := u3x1 h.g29.c2559 (neg2 b508) b40
  have b369 : ¬ v 369 := u3x0 h.g22.c2013 (neg2 b95) b40
  have b321 : ¬ v 321 := u3x0 h.g18.c1641 (neg2 b95) b40
  have b365 : ¬ v 365 := u6x2 (d10118 v h) b40 (neg2 b88) b367 b366 b369
  have b317 : ¬ v 317 := u6x2 (d10062 v h) b40 (neg2 b88) b318 b319 b321
  have b616 : ¬ v 616 := u2x0 h.g39.c3476 b66
  have b620 : ¬ v 620 := u2x0 h.g39.c3518 b66
  have b103 : ¬ v 103 := u4x1 (d10279 v h) b365 b615 b616
  have b104 : ¬ v 104 := u4x1 (d10287 v h) b317 b620 b619
  have b280 : ¬ v 280 := u2x0 h.g15.c1326 b103
  have b328 : ¬ v 328 := u2x0 h.g19.c1698 b104
  exact u8x8 (d17745 v h) b33 (neg2 b87) b328 b280 b25 (neg2 b95) b1 (neg2 b58)

theorem d18585 (v : Nat → Prop) (h : Inputs v) : v 15 ∨ v 32 ∨ ¬ v 87 ∨ v 25 ∨ v 1 ∨ ¬ v 58 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : ¬ v 15 := fun z => rejected (Or.inl z)
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inl z))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b367 : ¬ v 367 := u3x0 h.g22.c1995 (neg2 b58) b15
  have b319 : ¬ v 319 := u3x0 h.g18.c1623 (neg2 b58) b15
  exact u8x8 (d18583 v h) b32 b319 b367 (neg2 b87) b25 b1 (neg2 b58) (neg2 b94)

theorem d18586 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ v 26 ∨ ¬ v 508 ∨ v 20 ∨ v 444 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b306 : ¬ v 306 := u1x0 (d17290 v h) 
  have b208 : v 208 := u7x0 (d18576 v h) b20 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b333 : ¬ v 333 := u3x0 h.g19.c1740 (neg2 b94) b26
  have b285 : ¬ v 285 := u3x0 h.g15.c1368 (neg2 b94) b26
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b69 : ¬ v 69 := u2x1 (d13597 v h) b173
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b379 : v 379 := u3x0 (d4106 v h) b69 (neg2 b172)
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b378 : v 378 := u2x1 (d17489 v h) b173
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b70 : ¬ v 70 := u2x0 (d18220 v h) b5
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b19 : ¬ v 19 := u5x0 (d18524 v h) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b17 : v 17 := u7x0 (d18278 v h) b19 (neg2 b86) b20 (neg2 b58) b443 b444
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b547 : ¬ v 547 := u3x0 h.g31.c2755 (neg2 b378) b20
  have b603 : ¬ v 603 := u3x0 h.g38.c3349 (neg2 b378) b20
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b27 : v 27 := u7x0 (d18543 v h) b20 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b548 : ¬ v 548 := u3x0 h.g32.c2764 (neg2 b62) b20
  have b604 : ¬ v 604 := u3x0 h.g38.c3358 (neg2 b62) b20
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  have b2 : v 2 := u4x0 (d15548 v h) b137 (neg2 b58) b138
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b327 : ¬ v 327 := u3x0 h.g19.c1695 (neg2 b94) b25
  have b279 : ¬ v 279 := u3x0 h.g15.c1323 (neg2 b94) b25
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b102 : ¬ v 102 := u10x0 (d18580 v h) b85 b26 (neg2 b508) b20 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b254 : ¬ v 254 := u2x0 h.g14.c1219 b102
  have b259 : ¬ v 259 := u2x0 h.g14.c1233 b102
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b258 : v 258 := u6x5 (d9888 v h) b81 (neg2 b73) b259 b21 b257
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b23 : v 23 := u2x1 h.g14.c1232 (neg2 b258)
  have b14 : ¬ v 14 := u4x1 h.g2.c174 (neg2 b3) (neg2 b17) (neg2 b23)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b252 : v 252 := u6x4 (d9884 v h) b81 (neg2 b72) b254 b10 b253
  have b12 : v 12 := u2x1 h.g14.c1215 (neg2 b252)
  have b88 : v 88 := u2x1 h.g14.c1213 (neg2 b252)
  have b30 : ¬ v 30 := u4x3 h.g2.c212 (neg2 b6) (neg2 b12) (neg2 b27)
  have b22 : ¬ v 22 := u4x3 h.g2.c173 (neg2 b3) (neg2 b12) (neg2 b17)
  have b35 : v 35 := u3x2 h.g10.c902 (neg2 b172) (neg2 b88)
  have b8 : ¬ v 8 := u4x1 h.g2.c238 (neg2 b6) (neg2 b35) (neg2 b36)
  have b33 : ¬ v 33 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b35)
  have b101 : ¬ v 101 := u16x0 (d18581 v h) b33 (neg2 b88) b283 b331 b279 b327 b25 b325 b277 (neg2 b2) b333 b285 b26 b411 (neg2 b378)
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b217 : v 217 := u6x5 (d9860 v h) b80 (neg2 b72) b218 b219 b8
  have b87 : v 87 := u2x1 h.g12.c1075 (neg2 b217)
  have b16 : v 16 := u13x0 (d18584 v h) (neg2 b87) b33 (neg2 b35) (neg2 b88) (neg2 b95) b25 b1 (neg2 b78) (neg2 b508) (neg2 b58) (neg2 b94) (neg2 b27)
  have b32 : ¬ v 32 := u4x3 h.g2.c214 (neg2 b6) (neg2 b16) (neg2 b27)
  have b24 : ¬ v 24 := u4x3 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b17)
  have b15 : v 15 := u7x0 (d18585 v h) b32 (neg2 b87) b25 b1 (neg2 b58) (neg2 b94)
  have b11 : ¬ v 11 := u4x0 h.g0.c27 (neg2 b15) (neg2 b12) (neg2 b16)
  have b177 : ¬ v 177 := u2x0 h.g10.c925 b11
  have b307 : ¬ v 307 := u3x0 h.g17.c1531 (neg2 b58) b11
  have b179 : v 179 := u6x2 (d9833 v h) (neg2 b58) (neg2 b57) b177 b5 b178
  have b100 : v 100 := u2x1 h.g10.c929 (neg2 b179)
  have b310 : ¬ v 310 := u3x0 h.g17.c1555 (neg2 b100) b22
  have b353 : ¬ v 353 := u8x0 (d18128 v h) (neg2 b100) b24 b22 b604 b444 b603 b443
  have b305 : ¬ v 305 := u6x3 (d10043 v h) b30 (neg2 b94) b310 b307 b306
  have b550 : ¬ v 550 := u2x0 h.g32.c2776 b353
  exact u5x5 (d10143 v h) b305 (neg2 b86) b548 b547 b550

theorem d18587 (v : Nat → Prop) (h : Inputs v) : v 101 ∨ ¬ v 3 ∨ v 252 ∨ v 217 ∨ ¬ v 508 ∨ v 289 ∨ v 337 ∨ ¬ v 17 ∨ v 443 ∨ ¬ v 377 ∨ ¬ v 172 ∨ v 59 ∨ ¬ v 94 ∨ ¬ v 27 ∨ v 20 ∨ v 444 ∨ v 19 ∨ v 5 ∨ ¬ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : ¬ v 101 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b366 : ¬ v 366 := u1x0 (d17302 v h) 
  have b318 : ¬ v 318 := u1x0 (d17292 v h) 
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u3x2 h.g27.c2430 (neg2 b476) (neg2 b63)
  have b612 : ¬ v 612 := u3x0 (d13544 v h) (neg2 b508) (neg2 b476)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b223 : v 223 := u6x3 (d9864 v h) b80 (neg2 b73) b224 b20 b222
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  have b14 : ¬ v 14 := u4x1 h.g2.c174 (neg2 b3) (neg2 b17) (neg2 b23)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b8 : v 8 := u6x4 (d9860 v h) b80 (neg2 b72) b218 b219 b217
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b102 : v 102 := u2x1 h.g14.c1219 (neg2 b254)
  have b32 : ¬ v 32 := u4x3 h.g2.c214 (neg2 b6) (neg2 b16) (neg2 b27)
  have b24 : ¬ v 24 := u4x3 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b17)
  have b79 : v 79 := u18x7 (d18442 v h) b35 b81 (neg2 b102) b252 (neg2 b27) b19 (neg2 b172) b289 b337 (neg2 b377) b443 b59 b5 (neg2 b29) b444 (neg2 b6) b10
  have b321 : ¬ v 321 := u3x0 h.g18.c1640 (neg2 b94) b32
  have b369 : ¬ v 369 := u3x0 h.g22.c2012 (neg2 b94) b32
  have b367 : ¬ v 367 := u3x0 h.g22.c1997 (neg2 b79) b24
  have b319 : ¬ v 319 := u3x0 h.g18.c1625 (neg2 b79) b24
  have b365 : ¬ v 365 := u6x2 (d10116 v h) b24 (neg2 b86) b367 b366 b369
  have b317 : ¬ v 317 := u6x2 (d10060 v h) b24 (neg2 b86) b318 b319 b321
  have b614 : ¬ v 614 := u2x0 h.g39.c3452 b365
  exact u4x4 (d10271 v h) b317 b614 b612 (neg2 b102)

theorem d18588 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ ¬ v 508 ∨ v 20 ∨ v 444 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b282 : ¬ v 282 := u1x0 (d17285 v h) 
  have b330 : ¬ v 330 := u1x0 (d17295 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b366 : ¬ v 366 := u1x0 (d17302 v h) 
  have b318 : ¬ v 318 := u1x0 (d17292 v h) 
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u3x2 h.g27.c2430 (neg2 b476) (neg2 b63)
  have b612 : ¬ v 612 := u3x0 (d13544 v h) (neg2 b508) (neg2 b476)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b70 : ¬ v 70 := u2x0 (d18220 v h) b5
  have b208 : v 208 := u7x0 (d18576 v h) b20 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b69 : ¬ v 69 := u2x1 (d13597 v h) b173
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b378 : v 378 := u2x1 (d17489 v h) b173
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b19 : ¬ v 19 := u5x0 (d18524 v h) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b17 : v 17 := u7x0 (d18278 v h) b19 (neg2 b86) b20 (neg2 b58) b443 b444
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b377 : v 377 := u3x0 (d4092 v h) b69 (neg2 b172)
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b153 : ¬ v 153 := u2x0 h.g9.c817 (neg2 b94)
  have b27 : v 27 := u7x0 (d18543 v h) b20 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b285 : ¬ v 285 := u3x0 h.g15.c1368 (neg2 b94) b26
  have b333 : ¬ v 333 := u3x0 h.g19.c1740 (neg2 b94) b26
  have b85 : v 85 := u9x0 (d18586 v h) b26 (neg2 b508) b20 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b3 : v 3 := u15x2 (d18480 v h) (neg2 b508) (neg2 b85) (neg2 b29) b222 b252 b153 b26 (neg2 b27) b20 (neg2 b68) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b101 : v 101 := u20x0 (d18587 v h) (neg2 b3) b252 b217 (neg2 b508) b289 b337 (neg2 b17) b443 (neg2 b377) (neg2 b172) b59 (neg2 b94) (neg2 b27) b20 b444 b19 b5 (neg2 b6) b10
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b78 : ¬ v 78 := u9x1 (d14246 v h) (neg2 b101) b26 b4 (neg2 b85) b333 b285 b330 b282
  have b79 : v 79 := u14x4 (d18461 v h) b78 b19 b20 (neg2 b208) b443 (neg2 b68) b59 b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b152 : v 152 := u6x4 (d9817 v h) b78 (neg2 b74) b154 b153 b26
  have b30 : v 30 := u2x1 h.g9.c815 (neg2 b152)
  have b11 : ¬ v 11 := u4x1 h.g0.c79 (neg2 b9) (neg2 b29) (neg2 b30)
  have b177 : ¬ v 177 := u2x0 h.g10.c925 b11
  have b179 : v 179 := u6x2 (d9833 v h) (neg2 b58) (neg2 b57) b177 b5 b178
  have b100 : v 100 := u2x1 h.g10.c929 (neg2 b179)
  have b15 : v 15 := u2x1 h.g10.c931 (neg2 b179)
  have b259 : ¬ v 259 := u2x0 h.g14.c1234 (neg2 b100)
  have b32 : ¬ v 32 := u4x3 h.g0.c81 (neg2 b9) (neg2 b15) (neg2 b29)
  have b14 : ¬ v 14 := u14x1 (d18456 v h) (neg2 b3) b81 b259 (neg2 b85) (neg2 b17) b20 b257 b222 (neg2 b94) (neg2 b58) (neg2 b29) (neg2 b18) (neg2 b9)
  have b321 : ¬ v 321 := u3x0 h.g18.c1640 (neg2 b94) b32
  have b369 : ¬ v 369 := u3x0 h.g22.c2012 (neg2 b94) b32
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b102 : v 102 := u2x1 h.g14.c1219 (neg2 b254)
  have b24 : ¬ v 24 := u4x3 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b17)
  have b367 : ¬ v 367 := u3x0 h.g22.c1997 (neg2 b79) b24
  have b319 : ¬ v 319 := u3x0 h.g18.c1625 (neg2 b79) b24
  have b365 : ¬ v 365 := u6x2 (d10116 v h) b24 (neg2 b86) b367 b366 b369
  have b317 : ¬ v 317 := u6x2 (d10060 v h) b24 (neg2 b86) b318 b319 b321
  have b614 : ¬ v 614 := u2x0 h.g39.c3452 b365
  exact u4x4 (d10271 v h) b317 b614 b612 (neg2 b102)

theorem d18589 (v : Nat → Prop) (h : Inputs v) : v 95 ∨ v 88 ∨ v 252 ∨ ¬ v 29 ∨ v 81 ∨ ¬ v 377 ∨ v 59 ∨ ¬ v 27 ∨ v 5 ∨ ¬ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : ¬ v 95 := fun z => rejected (Or.inl z)
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inl z))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b77 : v 77 := u1x0 (d17293 v h) 
  have b76 : v 76 := u1x0 (d17277 v h) 
  have b272 : ¬ v 272 := u2x0 h.g14.c1269 b88
  have b267 : ¬ v 267 := u2x0 h.g14.c1255 b88
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b268 : ¬ v 268 := u2x0 h.g14.c1258 b95
  have b273 : ¬ v 273 := u2x0 h.g14.c1272 b95
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b51 : ¬ v 51 := u9x0 (d14239 v h) (neg2 b16) b273 (neg2 b29) b81 (neg2 b27) (neg2 b77) b272 (neg2 b6)
  have b390 : ¬ v 390 := u2x0 h.g23.c2092 b51
  have b389 : v 389 := u5x4 (d9716 v h) b59 (neg2 b377) b390 b5
  have b43 : v 43 := u2x1 h.g23.c2089 (neg2 b389)
  have b45 : ¬ v 45 := u4x3 h.g5.c463 (neg2 b27) (neg2 b29) (neg2 b43)
  have b48 : ¬ v 48 := u4x3 h.g3.c270 (neg2 b6) (neg2 b16) (neg2 b43)
  have b269 : v 269 := u6x5 (d9896 v h) b81 (neg2 b76) b268 b267 b45
  exact u2x2 h.g14.c1263 (neg2 b269) b48

theorem d18590 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 3 ∨ ¬ v 508 ∨ v 20 ∨ v 444 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b208 : v 208 := u7x0 (d18576 v h) b20 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b70 : ¬ v 70 := u2x0 (d18220 v h) b5
  have b69 : ¬ v 69 := u2x1 (d13597 v h) b173
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u3x2 h.g27.c2430 (neg2 b476) (neg2 b63)
  have b26 : v 26 := u8x0 (d18588 v h) (neg2 b508) b20 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b2 : ¬ v 2 := u4x0 h.g0.c66 (neg2 b9) (neg2 b26) (neg2 b29)
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b378 : v 378 := u2x1 (d17489 v h) b173
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b19 : ¬ v 19 := u5x0 (d18524 v h) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b17 : v 17 := u7x0 (d18278 v h) b19 (neg2 b86) b20 (neg2 b58) b443 b444
  have b377 : v 377 := u3x0 (d4092 v h) b69 (neg2 b172)
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b27 : v 27 := u7x0 (d18543 v h) b20 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b95 : v 95 := u11x0 (d18589 v h) b88 b252 (neg2 b29) b81 (neg2 b377) b59 (neg2 b27) b5 (neg2 b6) b10
  have b102 : ¬ v 102 := u9x4 (d18265 v h) b35 (neg2 b95) b19 (neg2 b86) b289 b337 b443 b444
  have b14 : ¬ v 14 := u19x2 (d18455 v h) b3 b35 (neg2 b508) (neg2 b95) (neg2 b85) (neg2 b27) (neg2 b17) b20 (neg2 b208) b443 (neg2 b68) b59 b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b254 : ¬ v 254 := u2x0 h.g14.c1219 b102
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  exact u6x6 (d9884 v h) b81 (neg2 b72) b254 b10 b252 b253

theorem d18591 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 508 ∨ v 20 ∨ v 444 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b208 : v 208 := u7x0 (d18576 v h) b20 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b70 : ¬ v 70 := u2x0 (d18220 v h) b5
  have b69 : ¬ v 69 := u2x1 (d13597 v h) b173
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u3x2 h.g27.c2430 (neg2 b476) (neg2 b63)
  have b26 : v 26 := u8x0 (d18588 v h) (neg2 b508) b20 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b2 : ¬ v 2 := u4x0 h.g0.c66 (neg2 b9) (neg2 b26) (neg2 b29)
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b378 : v 378 := u2x1 (d17489 v h) b173
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b19 : ¬ v 19 := u5x0 (d18524 v h) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b17 : v 17 := u7x0 (d18278 v h) b19 (neg2 b86) b20 (neg2 b58) b443 b444
  have b377 : v 377 := u3x0 (d4092 v h) b69 (neg2 b172)
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b27 : v 27 := u7x0 (d18543 v h) b20 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b35 : v 35 := u9x0 (d18590 v h) b3 (neg2 b508) b20 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b8 : ¬ v 8 := u4x1 h.g2.c238 (neg2 b6) (neg2 b35) (neg2 b36)
  have b34 : ¬ v 34 := u4x2 h.g5.c428 (neg2 b26) (neg2 b27) (neg2 b35)
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b88 : ¬ v 88 := u3x1 h.g8.c764 (neg2 b137) b34
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b95 : v 95 := u11x0 (d18589 v h) b88 b252 (neg2 b29) b81 (neg2 b377) b59 (neg2 b27) b5 (neg2 b6) b10
  have b159 : v 159 := u11x6 (d18443 v h) b34 b3 b158 (neg2 b35) b544 (neg2 b508) (neg2 b85) b78 (neg2 b58) (neg2 b6)
  have b99 : v 99 := u2x1 h.g9.c833 (neg2 b159)
  have b102 : ¬ v 102 := u2x1 h.g9.c834 (neg2 b159)
  have b254 : ¬ v 254 := u2x0 h.g14.c1220 (neg2 b99)
  have b259 : ¬ v 259 := u2x0 h.g14.c1233 b102
  exact u18x18 (d18457 v h) (neg2 b508) (neg2 b95) b259 b254 (neg2 b85) (neg2 b27) (neg2 b17) b20 (neg2 b208) b443 (neg2 b68) b59 b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)

theorem d18592 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 20 ∨ v 444 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b70 : ¬ v 70 := u2x0 (d18220 v h) b5
  have b208 : v 208 := u7x0 (d18576 v h) b20 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b69 : ¬ v 69 := u2x1 (d13597 v h) b173
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b378 : v 378 := u2x1 (d17489 v h) b173
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b19 : ¬ v 19 := u5x0 (d18524 v h) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b17 : v 17 := u7x0 (d18278 v h) b19 (neg2 b86) b20 (neg2 b58) b443 b444
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b27 : v 27 := u7x0 (d18543 v h) b20 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b29 : v 29 := u3x2 h.g27.c2430 (neg2 b476) (neg2 b63)
  have b26 : v 26 := u8x0 (d18588 v h) (neg2 b508) b20 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b21 : ¬ v 21 := u4x1 h.g3.c318 (neg2 b18) (neg2 b26) (neg2 b29)
  have b2 : ¬ v 2 := u4x0 h.g0.c66 (neg2 b9) (neg2 b26) (neg2 b29)
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b283 : ¬ v 283 := u3x0 h.g15.c1351 (neg2 b58) b2
  have b331 : ¬ v 331 := u3x0 h.g19.c1723 (neg2 b58) b2
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b3 : v 3 := u8x0 (d18591 v h) (neg2 b508) b20 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b102 : ¬ v 102 := u18x11 (d18569 v h) (neg2 b86) (neg2 b3) (neg2 b85) b331 b283 b21 (neg2 b26) b337 b289 (neg2 b58) b443 (neg2 b27) b20 b444 b19 (neg2 b6) b10
  have b95 : v 95 := u8x0 (d18302 v h) b81 (neg2 b17) b257 b21 (neg2 b3) b252 b10
  have b254 : ¬ v 254 := u2x0 h.g14.c1219 b102
  have b259 : ¬ v 259 := u2x0 h.g14.c1233 b102
  exact u18x18 (d18457 v h) (neg2 b508) (neg2 b95) b259 b254 (neg2 b85) (neg2 b27) (neg2 b17) b20 (neg2 b208) b443 (neg2 b68) b59 b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)

theorem d18593 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 102 ∨ v 3 ∨ v 20 ∨ v 444 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b208 : v 208 := u7x0 (d18576 v h) b20 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b70 : ¬ v 70 := u2x0 (d18220 v h) b5
  have b69 : ¬ v 69 := u2x1 (d13597 v h) b173
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b378 : v 378 := u2x1 (d17489 v h) b173
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b19 : ¬ v 19 := u5x0 (d18524 v h) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b547 : ¬ v 547 := u3x0 h.g31.c2755 (neg2 b378) b20
  have b508 : ¬ v 508 := u7x0 (d18592 v h) b20 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b21 : v 21 := u12x5 (d13453 v h) b20 b547 b508 b443 b575 b444 b19 (neg2 b86) b507 (neg2 b62) (neg2 b75)
  have b2 : ¬ v 2 := u4x0 h.g0.c38 (neg2 b9) (neg2 b18) (neg2 b21)
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b379 : v 379 := u3x0 (d4106 v h) b69 (neg2 b172)
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b17 : v 17 := u7x0 (d18278 v h) b19 (neg2 b86) b20 (neg2 b58) b443 b444
  have b377 : v 377 := u3x0 (d4092 v h) b69 (neg2 b172)
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b27 : v 27 := u7x0 (d18543 v h) b20 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b60 : ¬ v 60 := u3x1 h.g27.c2428 (neg2 b476) b26
  have b33 : v 33 := u7x5 (d15182 v h) b2 b508 (neg2 b379) b60 b10 b373
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b37 : ¬ v 37 := u4x3 h.g4.c340 (neg2 b17) (neg2 b21) (neg2 b33)
  have b88 : ¬ v 88 := u3x1 h.g8.c764 (neg2 b137) b34
  have b612 : v 612 := u10x3 (d14012 v h) (neg2 b102) (neg2 b379) b508 b34 b37 b10 b411 b507 b60
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b81 : ¬ v 81 := u2x1 h.g39.c3436 (neg2 b612)
  have b32 : v 32 := u3x2 h.g28.c2433 (neg2 b476) (neg2 b66)
  have b95 : v 95 := u11x0 (d18589 v h) b88 b252 (neg2 b29) b81 (neg2 b377) b59 (neg2 b27) b5 (neg2 b6) b10
  have b16 : ¬ v 16 := u4x1 h.g2.c214 (neg2 b6) (neg2 b27) (neg2 b32)
  have b254 : v 254 := u19x5 (d18460 v h) b3 b37 b26 b508 (neg2 b95) (neg2 b85) (neg2 b27) b20 (neg2 b208) b443 (neg2 b68) b59 b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  exact u2x2 h.g14.c1221 (neg2 b254) b16

theorem d18594 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ ¬ v 11 ∨ v 213 ∨ v 154 ∨ v 214 ∨ ¬ v 102 ∨ v 3 ∨ ¬ v 137 ∨ v 2 ∨ ¬ v 21 ∨ v 508 ∨ ¬ v 17 ∨ ¬ v 379 ∨ ¬ v 68 ∨ v 373 ∨ v 153 ∨ ¬ v 27 ∨ ¬ v 18 ∨ ¬ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b60 : ¬ v 60 := u3x1 h.g27.c2428 (neg2 b476) b26
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b544 : v 544 := u8x2 (d18422 v h) b3 b154 b26 (neg2 b27) b153 (neg2 b68) (neg2 b6)
  have b33 : v 33 := u7x5 (d15182 v h) b2 b508 (neg2 b379) b60 b10 b373
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b37 : ¬ v 37 := u4x3 h.g4.c340 (neg2 b17) (neg2 b21) (neg2 b33)
  have b7 : v 7 := u6x2 (d9856 v h) b80 (neg2 b57) b213 b212 b214
  have b612 : v 612 := u10x3 (d14012 v h) (neg2 b102) (neg2 b379) b508 b34 b37 b10 b411 b507 b60
  have b38 : ¬ v 38 := u4x3 h.g1.c104 (neg2 b7) (neg2 b11) (neg2 b36)
  exact u3x3 h.g39.c3442 (neg2 b612) (neg2 b64) b38

theorem d18595 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 81 ∨ v 29 ∨ ¬ v 102 ∨ v 289 ∨ v 337 ∨ v 443 ∨ ¬ v 172 ∨ v 263 ∨ ¬ v 27 ∨ v 444 ∨ v 19 ∨ ¬ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b263 : ¬ v 263 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b95 : ¬ v 95 := u9x1 (d18265 v h) b35 b19 (neg2 b86) (neg2 b102) b289 b337 b443 b444
  have b253 : v 253 := u10x8 (d13779 v h) b81 b29 (neg2 b27) b263 b88 b10 (neg2 b74) (neg2 b72) (neg2 b6)
  exact u2x2 h.g14.c1216 (neg2 b253) b95

theorem d18596 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 26 ∨ ¬ v 102 ∨ ¬ v 85 ∨ v 508 ∨ v 507 ∨ ¬ v 379 ∨ ¬ v 378 ∨ ¬ v 27 ∨ ¬ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b4 : ¬ v 4 := u4x0 h.g2.c204 (neg2 b6) (neg2 b26) (neg2 b27)
  have b8 : ¬ v 8 := u4x1 h.g2.c238 (neg2 b6) (neg2 b35) (neg2 b36)
  have b34 : ¬ v 34 := u4x2 h.g5.c428 (neg2 b26) (neg2 b27) (neg2 b35)
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b60 : v 60 := u9x8 (d15039 v h) b8 b10 (neg2 b379) b508 b4 (neg2 b62) b507 (neg2 b85)
  have b299 : ¬ v 299 := u7x4 (d11693 v h) (neg2 b62) (neg2 b379) b10 b8 b4 (neg2 b85)
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  exact u12x12 (d12964 v h) (neg2 b378) b507 b509 b612 b508 b34 b8 (neg2 b62) b544 b4 (neg2 b85) (neg2 b102)

theorem d18597 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ v 3 ∨ v 20 ∨ v 444 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b208 : v 208 := u7x0 (d18576 v h) b20 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b70 : ¬ v 70 := u2x0 (d18220 v h) b5
  have b69 : ¬ v 69 := u2x1 (d13597 v h) b173
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b378 : v 378 := u2x1 (d17489 v h) b173
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b19 : ¬ v 19 := u5x0 (d18524 v h) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b547 : ¬ v 547 := u3x0 h.g31.c2755 (neg2 b378) b20
  have b508 : ¬ v 508 := u7x0 (d18592 v h) b20 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b21 : v 21 := u12x5 (d13453 v h) b20 b547 b508 b443 b575 b444 b19 (neg2 b86) b507 (neg2 b62) (neg2 b75)
  have b2 : ¬ v 2 := u4x0 h.g0.c38 (neg2 b9) (neg2 b18) (neg2 b21)
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b17 : v 17 := u7x0 (d18278 v h) b19 (neg2 b86) b20 (neg2 b58) b443 b444
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b379 : v 379 := u3x0 (d4106 v h) b69 (neg2 b172)
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b263 : ¬ v 263 := u2x0 h.g14.c1245 (neg2 b94)
  have b153 : ¬ v 153 := u2x0 h.g9.c817 (neg2 b94)
  have b27 : v 27 := u7x0 (d18543 v h) b20 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b29 : ¬ v 29 := u9x0 (d18593 v h) (neg2 b102) b3 b20 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b351 : ¬ v 351 := u3x0 h.g21.c1875 (neg2 b94) b29
  have b303 : ¬ v 303 := u3x0 h.g17.c1503 (neg2 b94) b29
  have b101 : ¬ v 101 := u4x1 (d14810 v h) b29 (neg2 b94) b242
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b154 : ¬ v 154 := u2x0 h.g9.c819 b99
  have b223 : v 223 := u6x3 (d9864 v h) b80 (neg2 b73) b224 b20 b222
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  have b13 : ¬ v 13 := u4x1 h.g0.c52 (neg2 b9) (neg2 b21) (neg2 b23)
  have b143 : ¬ v 143 := u2x0 h.g9.c790 b13
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b142 : v 142 := u6x5 (d9809 v h) (neg2 b58) (neg2 b57) b144 b143 b2
  have b11 : v 11 := u2x1 h.g9.c787 (neg2 b142)
  have b26 : v 26 := u20x0 (d18594 v h) (neg2 b11) b213 b154 b214 (neg2 b102) b3 (neg2 b137) b2 (neg2 b21) b508 (neg2 b17) (neg2 b379) (neg2 b68) b373 b153 (neg2 b27) (neg2 b18) (neg2 b6) b10
  have b35 : ¬ v 35 := u11x0 (d18596 v h) (neg2 b26) (neg2 b102) (neg2 b85) b508 b507 (neg2 b379) (neg2 b378) (neg2 b27) (neg2 b6) b10
  have b81 : v 81 := u14x1 (d18595 v h) b35 b29 (neg2 b102) b289 b337 b443 (neg2 b172) b263 (neg2 b27) b444 b19 (neg2 b6) b10
  have b33 : v 33 := u3x2 h.g7.c619 (neg2 b68) (neg2 b81)
  have b37 : ¬ v 37 := u4x3 h.g4.c340 (neg2 b17) (neg2 b21) (neg2 b33)
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b301 : ¬ v 301 := u3x0 h.g17.c1490 (neg2 b81) b37
  have b349 : ¬ v 349 := u3x0 h.g21.c1862 (neg2 b81) b37
  exact u11x11 (d14848 v h) b10 b304 b508 b352 b351 b303 b301 b349 (neg2 b62) b507 (neg2 b85)

theorem d18598 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 20 ∨ v 444 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b208 : v 208 := u7x0 (d18576 v h) b20 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b70 : ¬ v 70 := u2x0 (d18220 v h) b5
  have b69 : ¬ v 69 := u2x1 (d13597 v h) b173
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b378 : v 378 := u2x1 (d17489 v h) b173
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b19 : ¬ v 19 := u5x0 (d18524 v h) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b547 : ¬ v 547 := u3x0 h.g31.c2755 (neg2 b378) b20
  have b508 : ¬ v 508 := u7x0 (d18592 v h) b20 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b21 : v 21 := u12x5 (d13453 v h) b20 b547 b508 b443 b575 b444 b19 (neg2 b86) b507 (neg2 b62) (neg2 b75)
  have b2 : ¬ v 2 := u4x0 h.g0.c38 (neg2 b9) (neg2 b18) (neg2 b21)
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b17 : v 17 := u7x0 (d18278 v h) b19 (neg2 b86) b20 (neg2 b58) b443 b444
  have b379 : v 379 := u3x0 (d4106 v h) b69 (neg2 b172)
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u7x0 (d18543 v h) b20 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b102 : ¬ v 102 := u8x0 (d18597 v h) b3 b20 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b254 : ¬ v 254 := u2x0 h.g14.c1219 b102
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b29 : v 29 := u3x2 h.g13.c1185 (neg2 b243) (neg2 b94)
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b60 : ¬ v 60 := u3x1 h.g27.c2428 (neg2 b476) b26
  have b37 : v 37 := u19x1 (d18460 v h) b3 b26 b508 (neg2 b95) b254 (neg2 b85) (neg2 b27) b20 (neg2 b208) b443 (neg2 b68) b59 b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b33 : v 33 := u7x5 (d15182 v h) b2 b508 (neg2 b379) b60 b10 b373
  exact u4x4 h.g4.c340 (neg2 b17) (neg2 b21) (neg2 b33) (neg2 b37)

theorem d18599 (v : Nat → Prop) (h : Inputs v) : v 60 ∨ v 4 ∨ ¬ v 3 ∨ ¬ v 85 ∨ v 2 ∨ v 508 ∨ v 507 ∨ ¬ v 379 ∨ v 373 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : ¬ v 60 := fun z => rejected (Or.inl z)
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b33 : v 33 := u7x5 (d15182 v h) b2 b508 (neg2 b379) b60 b10 b373
  have b8 : v 8 := u9x0 (d15039 v h) b10 (neg2 b379) b508 b4 (neg2 b62) b507 (neg2 b85) b60
  exact u4x4 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b33) (neg2 b36)

theorem d18600 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ v 29 ∨ ¬ v 26 ∨ ¬ v 3 ∨ ¬ v 85 ∨ v 508 ∨ v 289 ∨ v 337 ∨ ¬ v 17 ∨ ¬ v 379 ∨ ¬ v 377 ∨ ¬ v 68 ∨ ¬ v 378 ∨ ¬ v 172 ∨ v 263 ∨ ¬ v 27 ∨ v 444 ∨ v 19 ∨ ¬ v 18 ∨ ¬ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b263 : ¬ v 263 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b35 : ¬ v 35 := u11x0 (d18596 v h) (neg2 b26) (neg2 b102) (neg2 b85) b508 b507 (neg2 b379) (neg2 b378) (neg2 b27) (neg2 b6) b10
  have b81 : v 81 := u14x1 (d18595 v h) b35 b29 (neg2 b102) b289 b337 b443 (neg2 b172) b263 (neg2 b27) b444 b19 (neg2 b6) b10
  have b612 : ¬ v 612 := u2x0 h.g39.c3436 (neg2 b81)
  have b33 : v 33 := u3x2 h.g7.c619 (neg2 b68) (neg2 b81)
  have b40 : v 40 := u8x2 (d4989 v h) (neg2 b102) b35 b612 b508 b443 (neg2 b377) b444
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b16 : ¬ v 16 := u4x1 h.g2.c231 (neg2 b3) (neg2 b33) (neg2 b40)
  exact u8x8 (d18329 v h) b16 b612 (neg2 b85) b4 b8 b34 (neg2 b102) (neg2 b58)

theorem d18601 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 444 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b19 : ¬ v 19 := u5x0 (d18524 v h) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b70 : ¬ v 70 := u2x0 (d18220 v h) b5
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b27 : v 27 := u7x0 (d18543 v h) b20 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b208 : v 208 := u7x0 (d18576 v h) b20 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b263 : ¬ v 263 := u2x0 h.g14.c1245 (neg2 b94)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b69 : ¬ v 69 := u2x1 (d13597 v h) b173
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b378 : v 378 := u2x1 (d17489 v h) b173
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b377 : v 377 := u3x0 (d4092 v h) b69 (neg2 b172)
  have b379 : v 379 := u3x0 (d4106 v h) b69 (neg2 b172)
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b547 : ¬ v 547 := u3x0 h.g31.c2755 (neg2 b378) b20
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b17 : v 17 := u7x0 (d18278 v h) b19 (neg2 b86) b20 (neg2 b58) b443 b444
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b508 : ¬ v 508 := u7x0 (d18592 v h) b20 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b21 : v 21 := u12x5 (d13453 v h) b20 b547 b508 b443 b575 b444 b19 (neg2 b86) b507 (neg2 b62) (neg2 b75)
  have b2 : ¬ v 2 := u4x0 h.g0.c38 (neg2 b9) (neg2 b18) (neg2 b21)
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u7x0 (d18598 v h) b20 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b60 : v 60 := u10x0 (d18599 v h) b4 (neg2 b3) (neg2 b85) b2 b508 b507 (neg2 b379) b373 b10
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b29 : ¬ v 29 := u4x3 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b26)
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b102 : ¬ v 102 := u21x0 (d18600 v h) b29 (neg2 b26) (neg2 b3) (neg2 b85) b508 b289 b337 (neg2 b17) (neg2 b379) (neg2 b377) (neg2 b68) (neg2 b378) (neg2 b172) b263 (neg2 b27) b444 b19 (neg2 b18) (neg2 b6) b10
  exact u4x4 (d10000 v h) b102 b243 b242 b241

theorem d18602 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ ¬ v 68 ∨ v 33 ∨ v 572 ∨ v 60 ∨ v 612 ∨ v 3 ∨ v 34 ∨ ¬ v 20 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b572 : ¬ v 572 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b157 : ¬ v 157 := u2x0 h.g9.c827 b85
  have b138 : v 138 := u4x3 (d10387 v h) (neg2 b68) b137 b136
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b23 : v 23 := u10x2 (d18376 v h) b3 b33 (neg2 b138) b572 b60 b612 b34 (neg2 b102) (neg2 b58)
  have b158 : v 158 := u6x2 (d9820 v h) b78 (neg2 b75) b159 b157 b34
  have b39 : ¬ v 39 := u4x3 h.g4.c357 (neg2 b20) (neg2 b23) (neg2 b36)
  exact u2x2 h.g9.c832 (neg2 b158) b39

theorem d18603 (v : Nat → Prop) (h : Inputs v) : ¬ v 86 ∨ v 208 ∨ v 26 ∨ ¬ v 102 ∨ v 21 ∨ ¬ v 17 ∨ ¬ v 508 ∨ v 3 ∨ v 27 ∨ v 443 ∨ v 34 ∨ ¬ v 20 ∨ v 444 ∨ v 19 ∨ v 5 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b60 : ¬ v 60 := u3x1 h.g29.c2554 (neg2 b508) b34
  have b70 : ¬ v 70 := u2x0 (d18220 v h) b5
  have b69 : ¬ v 69 := u2x1 (d14891 v h) (neg2 b17)
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b612 : ¬ v 612 := u3x0 (d13544 v h) (neg2 b508) (neg2 b476)
  have b572 : ¬ v 572 := u3x0 h.g34.c3021 (neg2 b63) b10
  have b33 : ¬ v 33 := u4x2 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b36)
  have b85 : v 85 := u9x0 (d18602 v h) (neg2 b68) b33 b572 b60 b612 b3 b34 (neg2 b20)
  have b12 : v 12 := u6x1 (d15775 v h) b544 (neg2 b85) b3 (neg2 b58) b60
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b29 : v 29 := u3x2 h.g27.c2430 (neg2 b476) (neg2 b63)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b94 : ¬ v 94 := u11x2 (d13563 v h) b27 (neg2 b101) b337 b289 b443 b444 b336 b288 b19 (neg2 b86)
  have b93 : ¬ v 93 := u9x3 (d17888 v h) b19 b292 b340 (neg2 b86) b289 b337 b444 b443
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b177 : v 177 := u6x3 (d9833 v h) (neg2 b58) (neg2 b57) b179 b5 b178
  have b137 : v 137 := u4x1 (d10378 v h) (neg2 b62) b136 b138
  have b11 : v 11 := u2x1 h.g10.c925 (neg2 b177)
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b38 : ¬ v 38 := u10x1 (d18282 v h) b26 (neg2 b137) b3 b544 (neg2 b11) b218 b213 (neg2 b85) (neg2 b58)
  have b152 : ¬ v 152 := u2x0 h.g9.c815 b30
  have b157 : ¬ v 157 := u2x0 h.g9.c829 b38
  have b153 : v 153 := u6x3 (d9817 v h) b78 (neg2 b74) b154 b152 b26
  have b158 : v 158 := u6x2 (d9820 v h) b78 (neg2 b75) b159 b157 b34
  have b92 : v 92 := u2x1 h.g9.c816 (neg2 b153)
  have b95 : ¬ v 95 := u2x1 h.g9.c831 (neg2 b158)
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b258 : ¬ v 258 := u2x0 h.g14.c1230 b95
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b8 : ¬ v 8 := u10x2 (d15018 v h) b81 b253 b10 b21 (neg2 b20) (neg2 b62) b257 b252 b258
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  exact u12x12 (d18340 v h) (neg2 b17) b612 (neg2 b16) (neg2 b12) b8 b60 b3 b34 (neg2 b20) (neg2 b102) (neg2 b68) (neg2 b378)

theorem d18604 (v : Nat → Prop) (h : Inputs v) : v 208 ∨ v 26 ∨ ¬ v 102 ∨ v 21 ∨ ¬ v 17 ∨ ¬ v 508 ∨ v 3 ∨ v 27 ∨ v 443 ∨ v 34 ∨ ¬ v 20 ∨ v 444 ∨ v 19 ∨ v 5 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : ¬ v 208 := fun z => rejected (Or.inl z)
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b70 : ¬ v 70 := u2x0 (d18220 v h) b5
  have b69 : ¬ v 69 := u2x1 (d14891 v h) (neg2 b17)
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b29 : v 29 := u3x2 h.g27.c2430 (neg2 b476) (neg2 b63)
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b61 : ¬ v 61 := u3x1 h.g27.c2429 (neg2 b476) b27
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b575 : ¬ v 575 := u3x0 h.g34.c3051 (neg2 b377) b19
  have b607 : ¬ v 607 := u3x0 h.g38.c3389 (neg2 b377) b27
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b86 : ¬ v 86 := u16x0 (d18603 v h) b208 b26 (neg2 b102) b21 (neg2 b17) (neg2 b508) b3 b27 b443 b34 (neg2 b20) b444 b19 b5 (neg2 b9)
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b178 : v 178 := u6x5 (d9833 v h) (neg2 b58) (neg2 b57) b179 b177 b5
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b335 : ¬ v 335 := u9x0 (d18046 v h) b19 b27 b31 b608 b576 (neg2 b101) (neg2 b93) (neg2 b58)
  have b445 : v 445 := u4x1 (d10342 v h) b335 b443 b444
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b578 : v 578 := u6x3 (d10203 v h) b19 (neg2 b287) b576 b575 (neg2 b93)
  have b610 : v 610 := u6x2 (d10268 v h) b27 (neg2 b287) b608 (neg2 b101) b607
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  exact u3x3 h.g38.c3418 (neg2 b610) (neg2 b359) b31

theorem d18605 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ ¬ v 102 ∨ ¬ v 85 ∨ v 289 ∨ v 337 ∨ v 78 ∨ ¬ v 58 ∨ v 544 ∨ ¬ v 508 ∨ v 3 ∨ v 27 ∨ v 443 ∨ v 34 ∨ v 444 ∨ v 19 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b173 : ¬ v 173 := u5x4 (d7213 v h) (neg2 b476) b443 (neg2 b208) b444
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b35 : v 35 := u12x6 (d6234 v h) (neg2 b94) (neg2 b102) b289 b337 b443 (neg2 b86) b336 b288 b444 b19 b27
  have b8 : ¬ v 8 := u4x1 h.g2.c238 (neg2 b6) (neg2 b35) (neg2 b36)
  have b158 : v 158 := u11x2 (d18443 v h) b34 b3 (neg2 b35) b544 (neg2 b508) b159 (neg2 b85) b78 (neg2 b58) (neg2 b6)
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  exact u2x2 h.g9.c830 (neg2 b158) b92

theorem d18606 (v : Nat → Prop) (h : Inputs v) : ¬ v 86 ∨ v 25 ∨ v 2 ∨ ¬ v 101 ∨ ¬ v 102 ∨ ¬ v 85 ∨ v 289 ∨ v 337 ∨ ¬ v 68 ∨ ¬ v 378 ∨ ¬ v 17 ∨ v 544 ∨ v 60 ∨ v 608 ∨ v 612 ∨ v 3 ∨ v 27 ∨ v 443 ∨ ¬ v 20 ∨ v 444 ∨ v 19 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b12 : v 12 := u6x1 (d15775 v h) b544 (neg2 b85) b3 (neg2 b58) b60
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b543 : ¬ v 543 := u2x0 (d8449 v h) b3
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b94 : ¬ v 94 := u11x2 (d13563 v h) b27 (neg2 b101) b337 b289 b443 b444 b336 b288 b19 (neg2 b86)
  have b93 : ¬ v 93 := u9x3 (d17888 v h) b19 b292 b340 (neg2 b86) b289 b337 b444 b443
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b4 : v 4 := u16x3 (d18528 v h) b60 b25 b2 b608 (neg2 b85) b3 b544 (neg2 b172) b138 (neg2 b58) b543 b443 (neg2 b101) b27 b444
  have b8 : ¬ v 8 := u4x1 h.g2.c177 (neg2 b4) (neg2 b18) (neg2 b20)
  have b219 : v 219 := u6x3 (d9860 v h) b80 (neg2 b72) b218 b8 b217
  have b16 : ¬ v 16 := u12x2 (d18340 v h) (neg2 b17) b612 (neg2 b12) b8 b60 b3 b34 (neg2 b20) (neg2 b102) (neg2 b68) (neg2 b378)
  exact u2x2 h.g12.c1083 (neg2 b219) b16

theorem d18607 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ ¬ v 17 ∨ ¬ v 508 ∨ v 3 ∨ v 27 ∨ v 443 ∨ v 444 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b20 : v 20 := u6x0 (d18601 v h) b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b612 : ¬ v 612 := u3x0 (d13544 v h) (neg2 b508) (neg2 b476)
  have b60 : ¬ v 60 := u3x1 h.g29.c2554 (neg2 b508) b34
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b572 : ¬ v 572 := u3x0 h.g34.c3021 (neg2 b63) b10
  have b33 : ¬ v 33 := u4x2 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b36)
  have b70 : ¬ v 70 := u2x0 (d18220 v h) b5
  have b69 : ¬ v 69 := u2x1 (d14891 v h) (neg2 b17)
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b85 : v 85 := u9x0 (d18602 v h) (neg2 b68) b33 b572 b60 b612 b3 b34 (neg2 b20)
  have b21 : ¬ v 21 := u6x1 (d18360 v h) (neg2 b508) (neg2 b20) (neg2 b68) b444 (neg2 b18)
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b29 : v 29 := u3x2 h.g27.c2430 (neg2 b476) (neg2 b63)
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b19 : ¬ v 19 := u5x0 (d18524 v h) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b61 : ¬ v 61 := u3x1 h.g27.c2429 (neg2 b476) b27
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b575 : ¬ v 575 := u3x0 h.g34.c3051 (neg2 b377) b19
  have b607 : ¬ v 607 := u3x0 h.g38.c3389 (neg2 b377) b27
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : ¬ v 208 := u16x0 (d18605 v h) (neg2 b102) (neg2 b85) b289 b337 b78 (neg2 b58) b544 (neg2 b508) b3 b27 b443 b34 b444 b19 (neg2 b6)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b26 : v 26 := u15x1 (d18604 v h) b208 (neg2 b102) b21 (neg2 b17) (neg2 b508) b3 b27 b443 b34 (neg2 b20) b444 b19 b5 (neg2 b9)
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b2 : ¬ v 2 := u4x0 h.g0.c66 (neg2 b9) (neg2 b26) (neg2 b29)
  have b25 : ¬ v 25 := u4x2 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b26)
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b86 : ¬ v 86 := u22x0 (d18606 v h) b25 b2 (neg2 b101) (neg2 b102) (neg2 b85) b289 b337 (neg2 b68) (neg2 b378) (neg2 b17) b544 b60 b608 b612 b3 b27 b443 (neg2 b20) b444 b19 (neg2 b18)
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b178 : v 178 := u6x5 (d9833 v h) (neg2 b58) (neg2 b57) b179 b177 b5
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b335 : ¬ v 335 := u9x0 (d18046 v h) b19 b27 b31 b608 b576 (neg2 b101) (neg2 b93) (neg2 b58)
  have b445 : v 445 := u4x1 (d10342 v h) b335 b443 b444
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b578 : v 578 := u6x3 (d10203 v h) b19 (neg2 b287) b576 b575 (neg2 b93)
  have b610 : v 610 := u6x2 (d10268 v h) b27 (neg2 b287) b608 (neg2 b101) b607
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  exact u3x3 h.g38.c3418 (neg2 b610) (neg2 b359) b31

theorem d18608 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 508 ∨ v 3 ∨ v 27 ∨ v 443 ∨ v 444 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u3x2 h.g27.c2430 (neg2 b476) (neg2 b63)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b20 : v 20 := u6x0 (d18601 v h) b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b19 : ¬ v 19 := u5x0 (d18524 v h) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b70 : ¬ v 70 := u2x0 (d18220 v h) b5
  have b69 : ¬ v 69 := u2x1 (d14891 v h) (neg2 b17)
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b21 : ¬ v 21 := u6x1 (d18360 v h) (neg2 b508) (neg2 b20) (neg2 b68) b444 (neg2 b18)
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  have b102 : ¬ v 102 := u11x0 (d18607 v h) (neg2 b17) (neg2 b508) b3 b27 b443 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b259 : ¬ v 259 := u2x0 h.g14.c1233 b102
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b138 : ¬ v 138 := u3x1 (d11002 v h) (neg2 b243) b206
  have b173 : ¬ v 173 := u5x4 (d10492 v h) b443 b444 (neg2 b243) (neg2 b508)
  have b208 : v 208 := u4x1 (d10312 v h) (neg2 b243) b207 b206
  have b93 : ¬ v 93 := u3x1 h.g13.c1184 (neg2 b243) b21
  have b137 : v 137 := u4x1 (d10378 v h) (neg2 b62) b136 b138
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b88 : ¬ v 88 := u3x1 h.g8.c764 (neg2 b137) b34
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b100 : ¬ v 100 := u11x0 (d6446 v h) (neg2 b94) b336 b288 b289 b337 b443 b19 (neg2 b86) b444 b27
  have b79 : v 79 := u12x5 (d18441 v h) b27 b19 b93 (neg2 b86) (neg2 b94) (neg2 b58) b443 b5 (neg2 b29) b444 (neg2 b9)
  have b258 : v 258 := u6x5 (d9888 v h) b81 (neg2 b73) b259 b21 b257
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b23 : v 23 := u2x1 h.g14.c1232 (neg2 b258)
  have b177 : v 177 := u6x3 (d9833 v h) (neg2 b58) (neg2 b57) b179 b5 b178
  have b11 : ¬ v 11 := u14x4 (d18542 v h) (neg2 b508) (neg2 b79) (neg2 b29) (neg2 b23) (neg2 b17) (neg2 b208) b27 b548 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  exact u2x2 h.g10.c925 (neg2 b177) b11

theorem d18609 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ v 17 ∨ ¬ v 508 ∨ v 443 ∨ v 444 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u3x2 h.g27.c2430 (neg2 b476) (neg2 b63)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b20 : v 20 := u6x0 (d18601 v h) b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b19 : ¬ v 19 := u5x0 (d18524 v h) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b70 : ¬ v 70 := u2x0 (d18220 v h) b5
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b21 : v 21 := u10x1 (d18384 v h) b17 (neg2 b63) b19 (neg2 b20) (neg2 b58) b373 (neg2 b378) b444 (neg2 b18)
  have b2 : ¬ v 2 := u4x0 h.g0.c38 (neg2 b9) (neg2 b18) (neg2 b21)
  have b68 : ¬ v 68 := u6x3 (d18360 v h) (neg2 b508) (neg2 b21) (neg2 b20) b444 (neg2 b18)
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b69 : v 69 := u4x2 (d10396 v h) (neg2 b62) b68 b70
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b101 : ¬ v 101 := u6x4 (d18182 v h) b2 b26 (neg2 b6) (neg2 b58) (neg2 b69)
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  exact u4x4 (d10309 v h) b101 b208 b207 b206

theorem d18610 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 3 ∨ v 27 ∨ v 443 ∨ v 444 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b61 : ¬ v 61 := u3x1 h.g27.c2429 (neg2 b476) b27
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b539 : ¬ v 539 := u3x0 h.g30.c2672 (neg2 b377) b5
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b20 : v 20 := u6x0 (d18601 v h) b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b19 : ¬ v 19 := u5x0 (d18524 v h) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b70 : ¬ v 70 := u2x0 (d18220 v h) b5
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u3x2 h.g27.c2430 (neg2 b476) (neg2 b63)
  have b17 : ¬ v 17 := u10x0 (d18608 v h) (neg2 b508) b3 b27 b443 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b58 : ¬ v 58 := u9x0 (d18609 v h) b17 (neg2 b508) b443 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b69 : v 69 := u4x2 (d10396 v h) (neg2 b62) b68 b70
  have b85 : ¬ v 85 := u4x1 (d12064 v h) b3 b68 (neg2 b72)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b142 : ¬ v 142 := u2x0 h.g9.c785 b85
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b243 : ¬ v 243 := u5x2 (d10492 v h) b443 b444 (neg2 b508) (neg2 b173)
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b79 : ¬ v 79 := u7x1 (d18191 v h) b19 b292 b340 b5 b444 (neg2 b69)
  have b179 : v 179 := u7x1 (d18188 v h) b79 b27 b5 b208 (neg2 b69) (neg2 b9)
  have b188 : v 188 := u6x3 (d9841 v h) b79 (neg2 b74) b189 b187 b27
  have b100 : v 100 := u2x1 h.g10.c929 (neg2 b179)
  have b25 : v 25 := u7x2 (d18201 v h) (neg2 b179) b118 b58 b243 (neg2 b29) (neg2 b69)
  have b31 : v 31 := u2x1 h.g11.c956 (neg2 b188)
  have b21 : v 21 := u5x1 (d10006 v h) (neg2 b100) b243 b242 b241
  have b1 : ¬ v 1 := u4x0 h.g0.c60 (neg2 b9) (neg2 b25) (neg2 b29)
  have b13 : ¬ v 13 := u4x1 h.g0.c80 (neg2 b9) (neg2 b29) (neg2 b31)
  have b2 : ¬ v 2 := u4x0 h.g0.c38 (neg2 b9) (neg2 b18) (neg2 b21)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b78 : ¬ v 78 := u9x3 (d14362 v h) b7 b1 b2 (neg2 b62) b539 b3 b5 (neg2 b69)
  have b143 : ¬ v 143 := u2x0 h.g9.c790 b13
  exact u6x6 (d9808 v h) b78 (neg2 b57) b144 b143 b2 b142

theorem d18611 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 508 ∨ v 3 ∨ v 443 ∨ ¬ v 20 ∨ v 444 ∨ v 5 ∨ ¬ v 18 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b70 : ¬ v 70 := u2x0 (d18220 v h) b5
  have b69 : ¬ v 69 := u2x1 (d14891 v h) (neg2 b17)
  have b33 : ¬ v 33 := u4x2 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b36)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b21 : v 21 := u7x4 (d17801 v h) b33 b5 b508 b444 (neg2 b58) b443
  have b60 : v 60 := u6x3 (d15407 v h) b3 b508 (neg2 b58) b10 b33
  have b323 : v 323 := u6x0 (d16256 v h) (neg2 b20) (neg2 b21) (neg2 b68) (neg2 b376) (neg2 b18)
  have b275 : v 275 := u8x0 (d16438 v h) (neg2 b21) (neg2 b20) (neg2 b68) (neg2 b378) b59 (neg2 b60) (neg2 b18)
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b584 : ¬ v 584 := u3x0 h.g36.c3141 (neg2 b60) b34
  exact u6x6 (d15352 v h) (neg2 b323) b584 (neg2 b275) b612 (neg2 b75) b33

theorem d18612 (v : Nat → Prop) (h : Inputs v) : v 208 ∨ v 79 ∨ ¬ v 68 ∨ ¬ v 378 ∨ v 27 ∨ v 207 ∨ v 444 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : ¬ v 208 := fun z => rejected (Or.inl z)
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b20 : v 20 := u6x0 (d18601 v h) b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b29 : v 29 := u4x2 (d16465 v h) b208 b207 (neg2 b75)
  exact u13x13 (d18361 v h) b27 (neg2 b20) b208 b79 (neg2 b68) b59 (neg2 b378) b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)

theorem d18613 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 86 ∨ ¬ v 94 ∨ v 79 ∨ ¬ v 58 ∨ v 17 ∨ v 27 ∨ v 443 ∨ v 444 ∨ v 19 ∨ v 5 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b188 : ¬ v 188 := u2x0 h.g11.c955 (neg2 b94)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b100 : ¬ v 100 := u11x0 (d6446 v h) (neg2 b94) b336 b288 b289 b337 b443 b19 (neg2 b86) b444 b27
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b187 : v 187 := u6x4 (d9841 v h) b79 (neg2 b74) b189 b188 b27
  have b30 : v 30 := u2x1 h.g11.c953 (neg2 b187)
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b93 : v 93 := u12x2 (d18441 v h) b27 b19 (neg2 b86) (neg2 b94) b79 (neg2 b58) b443 b5 (neg2 b29) b444 (neg2 b9)
  have b11 : ¬ v 11 := u4x1 h.g0.c79 (neg2 b9) (neg2 b29) (neg2 b30)
  have b576 : v 576 := u6x3 (d18236 v h) b17 b19 (neg2 b93) (neg2 b58) b444
  have b177 : ¬ v 177 := u2x0 h.g10.c925 b11
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b178 : v 178 := u6x5 (d9833 v h) (neg2 b58) (neg2 b57) b179 b177 b5
  have b31 : v 31 := u3x2 h.g28.c2432 (neg2 b476) (neg2 b65)
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  exact u4x4 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29) (neg2 b31)

theorem d18614 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ v 612 ∨ v 12 ∨ ¬ v 38 ∨ ¬ v 35 ∨ ¬ v 102 ∨ ¬ v 86 ∨ v 59 ∨ ¬ v 58 ∨ v 17 ∨ v 508 ∨ ¬ v 377 ∨ v 34 ∨ v 444 ∨ v 19 ∨ v 5 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inl z))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b7 : ¬ v 7 := u4x0 h.g1.c104 (neg2 b11) (neg2 b36) (neg2 b38)
  have b37 : ¬ v 37 := u4x2 h.g1.c107 (neg2 b9) (neg2 b11) (neg2 b38)
  have b548 : v 548 := u8x0 (d18397 v h) b7 (neg2 b86) b17 b19 (neg2 b58) (neg2 b378) b444
  have b54 : ¬ v 54 := u9x0 (d14188 v h) (neg2 b38) b59 (neg2 b377) b7 (neg2 b36) (neg2 b35) (neg2 b378) b5
  have b281 : ¬ v 281 := u7x0 (d12167 v h) b37 b34 b507 (neg2 b102) b508 b612
  have b64 : v 64 := u2x1 h.g32.c2759 (neg2 b548)
  have b434 : ¬ v 434 := u2x0 h.g25.c2251 b54
  have b433 : ¬ v 433 := u2x0 h.g25.c2246 b281
  exact u5x5 (d9917 v h) (neg2 b64) (neg2 b380) b12 b434 b433

theorem d18615 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ ¬ v 58 ∨ v 3 ∨ v 27 ∨ v 443 ∨ v 444 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b20 : v 20 := u6x0 (d18601 v h) b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b508 : ¬ v 508 := u9x0 (d18610 v h) b3 b27 b443 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b17 : ¬ v 17 := u9x0 (d18611 v h) b508 b3 b443 (neg2 b20) b444 b5 (neg2 b18) b10
  have b61 : ¬ v 61 := u3x1 h.g27.c2429 (neg2 b476) b27
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b19 : ¬ v 19 := u5x0 (d18524 v h) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b208 : v 208 := u11x0 (d18612 v h) b79 (neg2 b68) (neg2 b378) b27 b207 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b173 : ¬ v 173 := u5x4 (d7213 v h) (neg2 b476) b443 (neg2 b208) b444
  have b101 : ¬ v 101 := u9x3 (d18345 v h) (neg2 b94) b19 b27 b79 b289 b337 b443 b444
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b69 : ¬ v 69 := u2x1 (d13597 v h) b173
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b137 : v 137 := u4x1 (d10378 v h) (neg2 b62) b136 b138
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b29 : ¬ v 29 := u12x0 (d18613 v h) (neg2 b86) (neg2 b94) b79 (neg2 b58) b17 b27 b443 b444 b19 b5 (neg2 b9)
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b35 : v 35 := u12x6 (d6234 v h) (neg2 b94) (neg2 b102) b289 b337 b443 (neg2 b86) b336 b288 b444 b19 b27
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b8 : ¬ v 8 := u4x1 h.g2.c238 (neg2 b6) (neg2 b35) (neg2 b36)
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b143 : ¬ v 143 := u2x0 h.g9.c788 b92
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b157 : v 157 := u6x4 (d9820 v h) b78 (neg2 b75) b158 b159 b34
  have b38 : v 38 := u2x1 h.g9.c829 (neg2 b157)
  have b12 : ¬ v 12 := u4x1 h.g2.c240 (neg2 b6) (neg2 b35) (neg2 b38)
  have b60 : v 60 := u6x5 (d15775 v h) b544 b12 (neg2 b85) b3 (neg2 b58)
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b11 : ¬ v 11 := u17x0 (d18614 v h) b612 b12 (neg2 b38) (neg2 b35) (neg2 b102) (neg2 b86) b59 (neg2 b58) b17 b508 (neg2 b377) b34 b444 b19 b5 (neg2 b9)
  have b142 : ¬ v 142 := u2x0 h.g9.c787 b11
  have b2 : v 2 := u5x0 (d18214 v h) b142 b143 b144 b69
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b4 : ¬ v 4 := u8x2 (d14808 v h) b101 b7 b8 (neg2 b476) b217 (neg2 b2) b212
  have b509 : v 509 := u12x2 (d12964 v h) (neg2 b378) b507 b612 b508 b34 b8 (neg2 b62) b544 b4 (neg2 b85) (neg2 b102)
  have b299 : ¬ v 299 := u7x4 (d11693 v h) (neg2 b62) (neg2 b379) b10 b8 b4 (neg2 b85)
  exact u2x2 h.g29.c2560 (neg2 b509) b299

theorem d18616 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ v 3 ∨ v 27 ∨ v 443 ∨ v 444 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b19 : ¬ v 19 := u5x0 (d18524 v h) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b70 : ¬ v 70 := u2x0 (d18220 v h) b5
  have b68 : ¬ v 68 := u10x0 (d18615 v h) (neg2 b58) b3 b27 b443 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b69 : v 69 := u4x2 (d10396 v h) (neg2 b62) b68 b70
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  exact u10x10 (d14193 v h) b27 (neg2 b58) (neg2 b101) b444 b443 b339 b291 (neg2 b62) b5 (neg2 b84)

theorem d18617 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 27 ∨ v 443 ∨ v 444 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b61 : ¬ v 61 := u3x1 h.g27.c2429 (neg2 b476) b27
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b539 : ¬ v 539 := u3x0 h.g30.c2672 (neg2 b377) b5
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b20 : v 20 := u6x0 (d18601 v h) b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b19 : ¬ v 19 := u5x0 (d18524 v h) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b70 : ¬ v 70 := u2x0 (d18220 v h) b5
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b508 : ¬ v 508 := u9x0 (d18610 v h) b3 b27 b443 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b17 : ¬ v 17 := u9x0 (d18611 v h) b508 b3 b443 (neg2 b20) b444 b5 (neg2 b18) b10
  have b58 : ¬ v 58 := u9x0 (d18616 v h) b3 b27 b443 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b69 : v 69 := u4x2 (d10396 v h) (neg2 b62) b68 b70
  have b85 : ¬ v 85 := u4x1 (d12064 v h) b3 b68 (neg2 b72)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b142 : ¬ v 142 := u2x0 h.g9.c785 b85
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b29 : v 29 := u4x2 (d16465 v h) b208 b207 (neg2 b75)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b79 : ¬ v 79 := u7x1 (d18191 v h) b19 b292 b340 b5 b444 (neg2 b69)
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b179 : v 179 := u7x1 (d18188 v h) b79 b27 b5 b208 (neg2 b69) (neg2 b9)
  have b188 : v 188 := u6x3 (d9841 v h) b79 (neg2 b74) b189 b187 b27
  have b100 : v 100 := u2x1 h.g10.c929 (neg2 b179)
  have b25 : v 25 := u7x2 (d18201 v h) (neg2 b179) b118 b58 b243 (neg2 b29) (neg2 b69)
  have b31 : v 31 := u2x1 h.g11.c956 (neg2 b188)
  have b21 : v 21 := u5x1 (d10006 v h) (neg2 b100) b243 b242 b241
  have b1 : ¬ v 1 := u4x0 h.g0.c60 (neg2 b9) (neg2 b25) (neg2 b29)
  have b13 : ¬ v 13 := u4x1 h.g0.c80 (neg2 b9) (neg2 b29) (neg2 b31)
  have b2 : ¬ v 2 := u4x0 h.g0.c38 (neg2 b9) (neg2 b18) (neg2 b21)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b78 : ¬ v 78 := u9x3 (d14362 v h) b7 b1 b2 (neg2 b62) b539 b3 b5 (neg2 b69)
  have b143 : ¬ v 143 := u2x0 h.g9.c790 b13
  exact u6x6 (d9808 v h) b78 (neg2 b57) b144 b143 b2 b142

theorem d18618 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ v 614 ∨ v 386 ∨ v 8 ∨ v 33 ∨ v 612 ∨ v 59 ∨ ¬ v 58 ∨ v 443 ∨ ¬ v 20 ∨ v 444 ∨ v 5 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inl z))
  have b386 : ¬ v 386 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b382 : v 382 := u2x0 h.g37.c3248 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b281 : ¬ v 281 := u5x0 (d10278 v h) b34 b614 b612 (neg2 b102)
  have b275 : ¬ v 275 := u5x0 (d10274 v h) b33 b614 b612 (neg2 b102)
  have b409 : ¬ v 409 := u2x0 h.g24.c2143 (neg2 b317)
  have b425 : ¬ v 425 := u2x0 h.g25.c2224 b281
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b426 : v 426 := u5x3 (d9909 v h) (neg2 b62) (neg2 b378) b8 b425
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b2 : v 2 := u5x4 (d9714 v h) b59 (neg2 b376) b385 b386
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b335 : ¬ v 335 := u3x1 h.g23.c2066 (neg2 b375) b5
  have b24 : ¬ v 24 := u8x0 (d17527 v h) (neg2 b2) (neg2 b18) (neg2 b52) b409 b59 (neg2 b382) (neg2 b20)
  have b445 : v 445 := u4x1 (d10342 v h) b335 b443 b444
  exact u3x3 h.g26.c2315 (neg2 b445) (neg2 b317) b24

theorem d18619 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 68 ∨ ¬ v 58 ∨ v 27 ∨ v 443 ∨ v 444 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b3 : v 3 := u8x0 (d18617 v h) b27 b443 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b20 : v 20 := u6x0 (d18601 v h) b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b19 : ¬ v 19 := u5x0 (d18524 v h) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b612 : ¬ v 612 := u3x0 (d13544 v h) (neg2 b508) (neg2 b476)
  have b60 : ¬ v 60 := u3x1 h.g29.c2554 (neg2 b508) b34
  have b17 : v 17 := u9x1 (d18609 v h) (neg2 b58) (neg2 b508) b443 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b21 : ¬ v 21 := u6x1 (d18360 v h) (neg2 b508) (neg2 b20) (neg2 b68) b444 (neg2 b18)
  have b33 : ¬ v 33 := u4x2 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b36)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b329 : v 329 := u9x0 (d18380 v h) (neg2 b17) b8 (neg2 b3) b60 b81 (neg2 b20) (neg2 b58) (neg2 b378)
  have b386 : ¬ v 386 := u2x0 h.g23.c2080 (neg2 b329)
  have b614 : ¬ v 614 := u3x0 h.g39.c3454 (neg2 b329) b34
  have b102 : ¬ v 102 := u13x0 (d18618 v h) b614 b386 b8 b33 b612 b59 (neg2 b58) b443 (neg2 b20) b444 b5 (neg2 b18)
  have b259 : ¬ v 259 := u2x0 h.g14.c1233 b102
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b173 : ¬ v 173 := u5x4 (d10492 v h) b443 b444 (neg2 b243) (neg2 b508)
  have b208 : v 208 := u4x1 (d10312 v h) (neg2 b243) b207 b206
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b101 : ¬ v 101 := u11x1 (d13563 v h) b27 (neg2 b94) b337 b289 b443 b444 b336 b288 b19 (neg2 b86)
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b258 : v 258 := u6x5 (d9888 v h) b81 (neg2 b73) b259 b21 b257
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b23 : v 23 := u2x1 h.g14.c1232 (neg2 b258)
  have b218 : v 218 := u6x2 (d9860 v h) b80 (neg2 b72) b219 b8 b217
  have b14 : ¬ v 14 := u4x1 h.g2.c174 (neg2 b3) (neg2 b17) (neg2 b23)
  exact u2x2 h.g12.c1080 (neg2 b218) b14

theorem d18620 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 508 ∨ ¬ v 68 ∨ ¬ v 58 ∨ ¬ v 3 ∨ v 443 ∨ ¬ v 20 ∨ v 444 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b33 : ¬ v 33 := u4x2 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b36)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b21 : v 21 := u7x4 (d17801 v h) b33 b5 b508 b444 (neg2 b58) b443
  have b2 : ¬ v 2 := u4x0 h.g0.c38 (neg2 b9) (neg2 b18) (neg2 b21)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b323 : v 323 := u6x0 (d16256 v h) (neg2 b20) (neg2 b21) (neg2 b68) (neg2 b376) (neg2 b18)
  have b509 : v 509 := u4x2 (d10463 v h) (neg2 b323) b33 b508
  exact u10x10 (d17381 v h) (neg2 b323) (neg2 b509) (neg2 b18) (neg2 b68) b8 b2 (neg2 b20) b7 (neg2 b378) b444

theorem d18621 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ ¬ v 58 ∨ v 27 ∨ v 443 ∨ v 444 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b3 : v 3 := u8x0 (d18617 v h) b27 b443 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b20 : v 20 := u6x0 (d18601 v h) b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b19 : ¬ v 19 := u5x0 (d18524 v h) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b508 : ¬ v 508 := u10x0 (d18619 v h) (neg2 b68) (neg2 b58) b27 b443 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b17 : ¬ v 17 := u11x0 (d18620 v h) b508 (neg2 b68) (neg2 b58) (neg2 b3) b443 (neg2 b20) b444 b5 (neg2 b18) (neg2 b9)
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b208 : v 208 := u11x0 (d18612 v h) b79 (neg2 b68) (neg2 b378) b27 b207 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b173 : ¬ v 173 := u5x4 (d7213 v h) (neg2 b476) b443 (neg2 b208) b444
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b29 : ¬ v 29 := u12x0 (d18613 v h) (neg2 b86) (neg2 b94) b79 (neg2 b58) b17 b27 b443 b444 b19 b5 (neg2 b9)
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b35 : v 35 := u12x6 (d6234 v h) (neg2 b94) (neg2 b102) b289 b337 b443 (neg2 b86) b336 b288 b444 b19 b27
  have b8 : ¬ v 8 := u4x1 h.g2.c238 (neg2 b6) (neg2 b35) (neg2 b36)
  have b33 : ¬ v 33 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b35)
  have b21 : v 21 := u7x4 (d17801 v h) b33 b5 b508 b444 (neg2 b58) b443
  have b2 : ¬ v 2 := u4x0 h.g0.c38 (neg2 b9) (neg2 b18) (neg2 b21)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b323 : v 323 := u6x0 (d16256 v h) (neg2 b20) (neg2 b21) (neg2 b68) (neg2 b376) (neg2 b18)
  have b509 : v 509 := u4x2 (d10463 v h) (neg2 b323) b33 b508
  exact u10x10 (d17381 v h) (neg2 b323) (neg2 b509) (neg2 b18) (neg2 b68) b8 b2 (neg2 b20) b7 (neg2 b378) b444

theorem d18622 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ v 27 ∨ v 443 ∨ v 444 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b19 : ¬ v 19 := u5x0 (d18524 v h) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b70 : ¬ v 70 := u2x0 (d18220 v h) b5
  have b68 : ¬ v 68 := u9x0 (d18621 v h) (neg2 b58) b27 b443 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b69 : v 69 := u4x2 (d10396 v h) (neg2 b62) b68 b70
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  exact u10x10 (d14193 v h) b27 (neg2 b58) (neg2 b101) b444 b443 b339 b291 (neg2 b62) b5 (neg2 b84)

theorem d18623 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 443 ∨ v 444 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b20 : v 20 := u6x0 (d18601 v h) b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b19 : ¬ v 19 := u5x0 (d18524 v h) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b70 : ¬ v 70 := u2x0 (d18220 v h) b5
  have b3 : v 3 := u8x0 (d18617 v h) b27 b443 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b58 : ¬ v 58 := u8x0 (d18622 v h) b27 b443 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b69 : v 69 := u4x2 (d10396 v h) (neg2 b62) b68 b70
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b79 : ¬ v 79 := u7x1 (d18191 v h) b19 b292 b340 b5 b444 (neg2 b69)
  have b179 : v 179 := u7x1 (d18188 v h) b79 b27 b5 b208 (neg2 b69) (neg2 b9)
  have b35 : v 35 := u11x2 (d18510 v h) b79 b27 (neg2 b20) b208 b243 (neg2 b69) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b98 : ¬ v 98 := u2x1 h.g10.c930 (neg2 b179)
  have b33 : ¬ v 33 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b35)
  exact u8x8 (d16960 v h) b98 b33 b123 b58 (neg2 b62) (neg2 b36) (neg2 b20) (neg2 b69)

theorem d18624 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 208 ∨ v 3 ∨ ¬ v 68 ∨ ¬ v 58 ∨ v 443 ∨ v 444 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b29 : v 29 := u4x2 (d16465 v h) b208 b207 (neg2 b75)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b27 : v 27 := u7x0 (d18623 v h) b443 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b20 : v 20 := u6x0 (d18601 v h) b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b19 : ¬ v 19 := u5x0 (d18524 v h) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b612 : ¬ v 612 := u3x0 (d13544 v h) (neg2 b508) (neg2 b476)
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b60 : ¬ v 60 := u3x1 h.g29.c2554 (neg2 b508) b34
  have b17 : v 17 := u9x1 (d18609 v h) (neg2 b58) (neg2 b508) b443 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b21 : ¬ v 21 := u6x1 (d18360 v h) (neg2 b508) (neg2 b20) (neg2 b68) b444 (neg2 b18)
  have b85 : v 85 := u16x0 (d18383 v h) (neg2 b508) b19 (neg2 b27) (neg2 b20) (neg2 b102) (neg2 b101) (neg2 b68) b59 (neg2 b378) b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b69 : ¬ v 69 := u2x1 (d14891 v h) (neg2 b17)
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b12 : v 12 := u6x1 (d15775 v h) b544 (neg2 b85) b3 (neg2 b58) b60
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b26 : ¬ v 26 := u16x2 (d18568 v h) b3 (neg2 b85) (neg2 b508) b69 (neg2 b102) b179 (neg2 b101) (neg2 b29) b208 (neg2 b27) b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b153 : v 153 := u8x5 (d18422 v h) b3 b154 b544 b26 (neg2 b27) (neg2 b68) (neg2 b6)
  have b92 : v 92 := u2x1 h.g9.c816 (neg2 b153)
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b4 : v 4 := u13x1 (d18527 v h) b26 (neg2 b16) b608 (neg2 b63) (neg2 b85) b3 b544 (neg2 b68) b543 b411 (neg2 b101) b10
  have b8 : v 8 := u12x4 (d18340 v h) (neg2 b17) b612 (neg2 b16) (neg2 b12) b60 b3 b34 (neg2 b20) (neg2 b102) (neg2 b68) (neg2 b378)
  exact u4x4 h.g2.c177 (neg2 b4) (neg2 b8) (neg2 b18) (neg2 b20)

theorem d18625 (v : Nat → Prop) (h : Inputs v) : v 208 ∨ v 3 ∨ ¬ v 68 ∨ ¬ v 58 ∨ v 443 ∨ v 444 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : ¬ v 208 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b27 : v 27 := u7x0 (d18623 v h) b443 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b20 : v 20 := u6x0 (d18601 v h) b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b19 : ¬ v 19 := u5x0 (d18524 v h) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b29 : v 29 := u4x2 (d16465 v h) b208 b207 (neg2 b75)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b508 : ¬ v 508 := u11x0 (d18624 v h) b208 b3 (neg2 b68) (neg2 b58) b443 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b17 : ¬ v 17 := u9x0 (d18611 v h) b508 b3 b443 (neg2 b20) b444 b5 (neg2 b18) b10
  have b79 : v 79 := u17x7 (d18400 v h) b3 b508 b19 (neg2 b27) (neg2 b20) b154 b243 (neg2 b68) b59 (neg2 b378) b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  exact u3x3 h.g7.c617 (neg2 b68) (neg2 b79) b17

theorem d18626 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ ¬ v 95 ∨ v 544 ∨ ¬ v 508 ∨ ¬ v 85 ∨ ¬ v 86 ∨ v 78 ∨ v 3 ∨ v 289 ∨ v 337 ∨ ¬ v 58 ∨ v 443 ∨ v 34 ∨ v 444 ∨ v 19 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b158 : ¬ v 158 := u2x0 h.g9.c831 (neg2 b95)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b35 : v 35 := u9x0 (d18265 v h) (neg2 b95) b19 (neg2 b86) (neg2 b102) b289 b337 b443 b444
  exact u11x11 (d18443 v h) b34 b3 b158 (neg2 b35) b544 (neg2 b508) b159 (neg2 b85) b78 (neg2 b58) (neg2 b6)

theorem d18627 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 3 ∨ ¬ v 68 ∨ ¬ v 58 ∨ v 443 ∨ v 444 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b208 : v 208 := u10x0 (d18625 v h) b3 (neg2 b68) (neg2 b58) b443 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b173 : ¬ v 173 := u5x4 (d7213 v h) (neg2 b476) b443 (neg2 b208) b444
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b20 : v 20 := u6x0 (d18601 v h) b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b88 : ¬ v 88 := u3x1 h.g8.c764 (neg2 b137) b34
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b27 : v 27 := u7x0 (d18623 v h) b443 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b19 : ¬ v 19 := u5x0 (d18524 v h) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b60 : ¬ v 60 := u3x1 h.g29.c2554 (neg2 b508) b34
  have b17 : v 17 := u9x1 (d18609 v h) (neg2 b58) (neg2 b508) b443 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b21 : ¬ v 21 := u6x1 (d18360 v h) (neg2 b508) (neg2 b20) (neg2 b68) b444 (neg2 b18)
  have b29 : v 29 := u3x2 h.g27.c2430 (neg2 b476) (neg2 b63)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b33 : ¬ v 33 := u4x2 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b36)
  have b95 : v 95 := u11x0 (d18589 v h) b88 b252 (neg2 b29) b81 (neg2 b377) b59 (neg2 b27) b5 (neg2 b6) b10
  have b102 : ¬ v 102 := u16x0 (d18626 v h) (neg2 b95) b544 (neg2 b508) (neg2 b85) (neg2 b86) b78 b3 b289 b337 (neg2 b58) b443 b34 b444 b19 (neg2 b6)
  have b254 : ¬ v 254 := u2x0 h.g14.c1219 b102
  have b259 : ¬ v 259 := u2x0 h.g14.c1233 b102
  have b253 : v 253 := u6x5 (d9884 v h) b81 (neg2 b72) b254 b10 b252
  have b258 : v 258 := u6x5 (d9888 v h) b81 (neg2 b73) b259 b21 b257
  have b14 : v 14 := u2x1 h.g14.c1218 (neg2 b253)
  have b23 : v 23 := u2x1 h.g14.c1232 (neg2 b258)
  have b31 : ¬ v 31 := u4x3 h.g2.c213 (neg2 b6) (neg2 b14) (neg2 b27)
  have b4 : ¬ v 4 := u4x0 h.g2.c180 (neg2 b14) (neg2 b18) (neg2 b23)
  have b8 : ¬ v 8 := u4x0 h.g2.c189 (neg2 b14) (neg2 b20) (neg2 b23)
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b323 : ¬ v 323 := u7x0 (d18341 v h) b4 b544 b60 (neg2 b85) b3 b543
  have b329 : v 329 := u7x0 (d18327 v h) (neg2 b17) b60 b8 b3 (neg2 b20) (neg2 b378)
  have b584 : ¬ v 584 := u2x0 h.g36.c3138 b65
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b586 : ¬ v 586 := u3x0 h.g36.c3157 (neg2 b329) b34
  have b275 : ¬ v 275 := u5x0 (d10484 v h) b33 b586 (neg2 b95) b584
  have b389 : v 389 := u5x4 (d9716 v h) b59 (neg2 b377) b390 b5
  exact u2x2 h.g23.c2087 (neg2 b389) b275

theorem d18628 (v : Nat → Prop) (h : Inputs v) : v 154 ∨ v 21 ∨ ¬ v 102 ∨ ¬ v 29 ∨ v 79 ∨ v 508 ∨ ¬ v 85 ∨ v 78 ∨ v 3 ∨ ¬ v 58 ∨ v 443 ∨ v 444 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b154 : ¬ v 154 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b27 : v 27 := u7x0 (d18623 v h) b443 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b20 : v 20 := u6x0 (d18601 v h) b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b19 : ¬ v 19 := u5x0 (d18524 v h) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b243 : v 243 := u18x8 (d18399 v h) b21 b78 b3 b508 b19 (neg2 b27) (neg2 b20) b154 b79 (neg2 b58) (neg2 b378) b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b92 : ¬ v 92 := u3x1 h.g13.c1183 (neg2 b243) b10
  have b35 : v 35 := u9x1 (d18333 v h) (neg2 b95) b19 (neg2 b102) b79 b289 b337 b443 b444
  have b26 : ¬ v 26 := u11x1 (d18596 v h) (neg2 b35) (neg2 b102) (neg2 b85) b508 b507 (neg2 b379) (neg2 b378) (neg2 b27) (neg2 b6) b10
  exact u9x9 (d14553 v h) b78 (neg2 b35) b26 b34 b154 b159 (neg2 b27) (neg2 b62) b92

theorem d18629 (v : Nat → Prop) (h : Inputs v) : ¬ v 154 ∨ ¬ v 102 ∨ ¬ v 29 ∨ v 79 ∨ ¬ v 85 ∨ v 78 ∨ v 3 ∨ v 289 ∨ v 337 ∨ ¬ v 58 ∨ ¬ v 27 ∨ v 443 ∨ v 34 ∨ v 444 ∨ v 19 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b154 : v 154 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b99 : v 99 := u2x1 h.g9.c819 (neg2 b154)
  have b243 : v 243 := u5x2 (d10005 v h) (neg2 b99) b10 b242 b241
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b158 : ¬ v 158 := u2x0 h.g9.c831 (neg2 b95)
  have b35 : v 35 := u9x1 (d18333 v h) (neg2 b95) b19 (neg2 b102) b79 b289 b337 b443 b444
  have b157 : v 157 := u6x4 (d9820 v h) b78 (neg2 b75) b158 b159 b34
  have b8 : ¬ v 8 := u4x1 h.g2.c238 (neg2 b6) (neg2 b35) (neg2 b36)
  have b612 : v 612 := u10x2 (d18444 v h) (neg2 b154) (neg2 b35) (neg2 b102) (neg2 b85) (neg2 b27) (neg2 b58) (neg2 b29) (neg2 b6) (neg2 b9)
  have b38 : v 38 := u2x1 h.g9.c829 (neg2 b157)
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b60 : ¬ v 60 := u3x1 h.g39.c3438 (neg2 b612) b34
  have b12 : ¬ v 12 := u4x1 h.g2.c240 (neg2 b6) (neg2 b35) (neg2 b38)
  exact u6x6 (d15775 v h) b544 b12 (neg2 b85) b3 (neg2 b58) b60

theorem d18630 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ ¬ v 29 ∨ v 3 ∨ ¬ v 68 ∨ ¬ v 58 ∨ v 443 ∨ v 444 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b20 : v 20 := u6x0 (d18601 v h) b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b508 : ¬ v 508 := u10x0 (d18627 v h) b3 (neg2 b68) (neg2 b58) b443 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b17 : ¬ v 17 := u9x0 (d18611 v h) b508 b3 b443 (neg2 b20) b444 b5 (neg2 b18) b10
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b208 : v 208 := u10x0 (d18625 v h) b3 (neg2 b68) (neg2 b58) b443 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b173 : ¬ v 173 := u5x4 (d7213 v h) (neg2 b476) b443 (neg2 b208) b444
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b27 : v 27 := u7x0 (d18623 v h) b443 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b19 : ¬ v 19 := u5x0 (d18524 v h) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b154 : ¬ v 154 := u17x0 (d18629 v h) (neg2 b102) (neg2 b29) b79 (neg2 b85) b78 b3 b289 b337 (neg2 b58) (neg2 b27) b443 b34 b444 b19 (neg2 b6) (neg2 b9)
  have b243 : v 243 := u17x6 (d18400 v h) b3 b508 b19 (neg2 b27) (neg2 b20) b154 b79 (neg2 b68) b59 (neg2 b378) b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b21 : v 21 := u16x1 (d18628 v h) b154 (neg2 b102) (neg2 b29) b79 b508 (neg2 b85) b78 b3 (neg2 b58) b443 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b92 : ¬ v 92 := u3x1 h.g13.c1183 (neg2 b243) b10
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b35 : v 35 := u9x1 (d18333 v h) (neg2 b95) b19 (neg2 b102) b79 b289 b337 b443 b444
  exact u9x9 (d14553 v h) b78 (neg2 b35) b26 b34 b154 b159 (neg2 b27) (neg2 b62) b92

theorem d18631 (v : Nat → Prop) (h : Inputs v) : v 81 ∨ ¬ v 8 ∨ v 21 ∨ v 102 ∨ v 252 ∨ v 257 ∨ ¬ v 20 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : ¬ v 81 := fun z => rejected (Or.inl z)
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b102 : ¬ v 102 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b257 : ¬ v 257 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b259 : ¬ v 259 := u2x0 h.g14.c1233 b102
  have b254 : ¬ v 254 := u2x0 h.g14.c1219 b102
  have b253 : v 253 := u6x5 (d9884 v h) b81 (neg2 b72) b254 b10 b252
  have b258 : v 258 := u6x5 (d9888 v h) b81 (neg2 b73) b259 b21 b257
  have b14 : v 14 := u2x1 h.g14.c1218 (neg2 b253)
  have b23 : v 23 := u2x1 h.g14.c1232 (neg2 b258)
  exact u4x4 h.g2.c189 (neg2 b8) (neg2 b14) (neg2 b20) (neg2 b23)

theorem d18632 (v : Nat → Prop) (h : Inputs v) : v 584 ∨ v 35 ∨ ¬ v 33 ∨ ¬ v 95 ∨ v 61 ∨ v 17 ∨ v 508 ∨ ¬ v 58 ∨ v 443 ∨ ¬ v 20 ∨ v 444 ∨ v 5 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b584 : ¬ v 584 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b39 : v 39 := u8x0 (d18419 v h) b584 (neg2 b95) b35 b508 (neg2 b58) b443 b444
  have b23 : ¬ v 23 := u4x1 h.g4.c357 (neg2 b20) (neg2 b36) (neg2 b39)
  have b287 : ¬ v 287 := u9x0 (d18420 v h) (neg2 b39) b584 (neg2 b95) b35 b508 (neg2 b58) b5 (neg2 b9)
  have b449 : ¬ v 449 := u2x0 h.g26.c2328 b287
  have b469 : ¬ v 469 := u2x0 h.g27.c2383 b287
  have b450 : v 450 := u4x2 (d9742 v h) b61 b449 b17
  have b470 : v 470 := u5x3 (d9944 v h) b61 (neg2 b381) b23 b469
  have b49 : v 49 := u2x1 h.g26.c2333 (neg2 b450)
  have b55 : v 55 := u2x1 h.g27.c2388 (neg2 b470)
  exact u4x4 h.g6.c538 (neg2 b33) (neg2 b39) (neg2 b49) (neg2 b55)

theorem d18633 (v : Nat → Prop) (h : Inputs v) : ¬ v 584 ∨ v 254 ∨ v 252 ∨ ¬ v 27 ∨ ¬ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b584 : v 584 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b254 : ¬ v 254 := fun z => rejected (Or.inr (Or.inl z))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b65 : v 65 := u2x1 h.g36.c3138 (neg2 b584)
  have b81 : ¬ v 81 := u2x1 h.g36.c3139 (neg2 b584)
  have b31 : v 31 := u3x2 h.g28.c2432 (neg2 b476) (neg2 b65)
  have b253 : v 253 := u6x5 (d9884 v h) b81 (neg2 b72) b254 b10 b252
  have b14 : ¬ v 14 := u4x1 h.g2.c213 (neg2 b6) (neg2 b27) (neg2 b31)
  exact u2x2 h.g14.c1218 (neg2 b253) b14

theorem d18634 (v : Nat → Prop) (h : Inputs v) : v 81 ∨ v 8 ∨ v 63 ∨ v 21 ∨ v 102 ∨ v 257 ∨ ¬ v 85 ∨ ¬ v 58 ∨ ¬ v 20 ∨ ¬ v 18 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : ¬ v 81 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b102 : ¬ v 102 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b257 : ¬ v 257 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b259 : ¬ v 259 := u2x0 h.g14.c1233 b102
  have b254 : ¬ v 254 := u2x0 h.g14.c1219 b102
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b253 : v 253 := u6x5 (d9884 v h) b81 (neg2 b72) b254 b10 b252
  have b258 : v 258 := u6x5 (d9888 v h) b81 (neg2 b73) b259 b21 b257
  have b14 : v 14 := u2x1 h.g14.c1218 (neg2 b253)
  have b23 : v 23 := u2x1 h.g14.c1232 (neg2 b258)
  have b4 : ¬ v 4 := u4x0 h.g2.c180 (neg2 b14) (neg2 b18) (neg2 b23)
  have b299 : ¬ v 299 := u7x4 (d11693 v h) (neg2 b62) (neg2 b379) b10 b8 b4 (neg2 b85)
  have b517 : ¬ v 517 := u2x0 h.g29.c2591 b299
  have b533 : ¬ v 533 := u2x0 h.g30.c2635 b299
  have b518 : v 518 := u5x4 (d9976 v h) b63 (neg2 b376) b34 b517
  have b50 : ¬ v 50 := u8x1 (d16507 v h) (neg2 b23) (neg2 b36) b533 b63 (neg2 b20) (neg2 b381) (neg2 b18)
  exact u2x2 h.g30.c2596 (neg2 b518) b50

theorem d18635 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ v 37 ∨ ¬ v 35 ∨ ¬ v 33 ∨ v 102 ∨ v 17 ∨ v 508 ∨ ¬ v 85 ∨ ¬ v 86 ∨ ¬ v 94 ∨ v 3 ∨ ¬ v 68 ∨ ¬ v 58 ∨ ¬ v 27 ∨ v 444 ∨ v 19 ∨ ¬ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : ¬ v 102 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b8 : ¬ v 8 := u4x1 h.g2.c238 (neg2 b6) (neg2 b35) (neg2 b36)
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b25 : ¬ v 25 := u4x0 h.g5.c422 (neg2 b27) (neg2 b33) (neg2 b35)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b254 : ¬ v 254 := u2x0 h.g14.c1219 b102
  have b584 : ¬ v 584 := u6x0 (d18633 v h) b254 b252 (neg2 b27) (neg2 b6) b10
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b153 : ¬ v 153 := u2x0 h.g9.c817 (neg2 b94)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b1 : v 1 := u7x0 (d18425 v h) b17 b25 (neg2 b101) (neg2 b86) (neg2 b94) (neg2 b58)
  have b26 : v 26 := u8x3 (d18422 v h) b3 b154 b544 (neg2 b27) b153 (neg2 b68) (neg2 b6)
  have b7 : ¬ v 7 := u4x1 h.g1.c87 (neg2 b1) (neg2 b33) (neg2 b36)
  have b4 : ¬ v 4 := u4x0 h.g2.c204 (neg2 b6) (neg2 b26) (neg2 b27)
  have b548 : v 548 := u8x0 (d18397 v h) b7 (neg2 b86) b17 b19 (neg2 b58) (neg2 b378) b444
  have b299 : ¬ v 299 := u7x4 (d11693 v h) (neg2 b62) (neg2 b379) b10 b8 b4 (neg2 b85)
  have b64 : v 64 := u2x1 h.g32.c2759 (neg2 b548)
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b30 : v 30 := u3x2 h.g28.c2431 (neg2 b476) (neg2 b64)
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b38 : ¬ v 38 := u4x3 h.g5.c436 (neg2 b27) (neg2 b30) (neg2 b35)
  have b546 : ¬ v 546 := u3x0 h.g31.c2740 (neg2 b347) b10
  have b586 : ¬ v 586 := u3x0 h.g36.c3160 (neg2 b347) b37
  have b305 : ¬ v 305 := u6x1 (d10216 v h) b38 b586 (neg2 b95) b584 b583
  exact u5x5 (d10135 v h) b305 b546 b544 b543 (neg2 b85)

theorem d18636 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ ¬ v 29 ∨ v 3 ∨ ¬ v 68 ∨ ¬ v 58 ∨ v 443 ∨ v 444 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b27 : v 27 := u7x0 (d18623 v h) b443 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b208 : v 208 := u10x0 (d18625 v h) b3 (neg2 b68) (neg2 b58) b443 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b173 : ¬ v 173 := u5x4 (d7213 v h) (neg2 b476) b443 (neg2 b208) b444
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b102 : ¬ v 102 := u11x0 (d18630 v h) (neg2 b29) b3 (neg2 b68) (neg2 b58) b443 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b254 : ¬ v 254 := u2x0 h.g14.c1219 b102
  have b584 : ¬ v 584 := u6x0 (d18633 v h) b254 b252 (neg2 b27) (neg2 b6) b10
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b158 : ¬ v 158 := u2x0 h.g9.c831 (neg2 b95)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b20 : v 20 := u6x0 (d18601 v h) b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b19 : ¬ v 19 := u5x0 (d18524 v h) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b508 : ¬ v 508 := u10x0 (d18627 v h) b3 (neg2 b68) (neg2 b58) b443 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b17 : ¬ v 17 := u9x0 (d18611 v h) b508 b3 b443 (neg2 b20) b444 b5 (neg2 b18) b10
  have b61 : ¬ v 61 := u10x0 (d16482 v h) b19 b444 b17 (neg2 b20) b373 (neg2 b68) (neg2 b378) (neg2 b75) (neg2 b18)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b33 : v 33 := u7x0 (d17801 v h) b5 b508 b444 b21 (neg2 b58) b443
  have b93 : ¬ v 93 := u3x1 h.g13.c1184 (neg2 b243) b21
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b35 : v 35 := u13x1 (d18632 v h) b584 (neg2 b33) (neg2 b95) b61 b17 b508 (neg2 b58) b443 (neg2 b20) b444 b5 (neg2 b9)
  have b8 : ¬ v 8 := u4x1 h.g2.c238 (neg2 b6) (neg2 b35) (neg2 b36)
  have b37 : ¬ v 37 := u4x3 h.g5.c435 (neg2 b27) (neg2 b29) (neg2 b35)
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b101 : ¬ v 101 := u18x0 (d18635 v h) b37 (neg2 b35) (neg2 b33) b102 b17 b508 (neg2 b85) (neg2 b86) (neg2 b94) b3 (neg2 b68) (neg2 b58) (neg2 b27) b444 b19 (neg2 b6) b10
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b218 : v 218 := u6x2 (d17957 v h) b8 b136 b219 (neg2 b208) (neg2 b68)
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b31 : ¬ v 31 := u4x3 h.g2.c213 (neg2 b6) (neg2 b14) (neg2 b27)
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b576 : ¬ v 576 := u2x0 h.g35.c3056 b65
  have b548 : v 548 := u11x2 (d13584 v h) (neg2 b377) b576 b508 b444 b443 b21 (neg2 b75) b507 b19 (neg2 b86)
  have b64 : v 64 := u2x1 h.g32.c2759 (neg2 b548)
  have b30 : v 30 := u3x2 h.g28.c2431 (neg2 b476) (neg2 b64)
  have b12 : ¬ v 12 := u4x1 h.g2.c212 (neg2 b6) (neg2 b27) (neg2 b30)
  have b11 : ¬ v 11 := u4x1 h.g0.c79 (neg2 b9) (neg2 b29) (neg2 b30)
  have b38 : ¬ v 38 := u4x3 h.g5.c436 (neg2 b27) (neg2 b30) (neg2 b35)
  have b60 : v 60 := u6x5 (d15775 v h) b544 b12 (neg2 b85) b3 (neg2 b58)
  have b177 : ¬ v 177 := u2x0 h.g10.c925 b11
  have b157 : ¬ v 157 := u2x0 h.g9.c829 b38
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b179 : v 179 := u6x2 (d9833 v h) (neg2 b58) (neg2 b57) b177 b5 b178
  have b159 : v 159 := u6x3 (d9820 v h) b78 (neg2 b75) b158 b157 b34
  have b22 : ¬ v 22 := u4x1 h.g3.c319 (neg2 b18) (neg2 b26) (neg2 b30)
  have b100 : v 100 := u2x1 h.g10.c929 (neg2 b179)
  have b40 : v 40 := u2x1 h.g9.c835 (neg2 b159)
  have b604 : ¬ v 604 := u3x0 h.g38.c3360 (neg2 b64) b22
  have b24 : v 24 := u12x4 (d18132 v h) b544 b3 b12 (neg2 b30) (neg2 b100) b604 (neg2 b85) b444 (neg2 b18) (neg2 b58) b443
  exact u4x4 h.g4.c358 (neg2 b20) (neg2 b24) (neg2 b36) (neg2 b40)

theorem d18637 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ v 17 ∨ ¬ v 68 ∨ ¬ v 58 ∨ ¬ v 20 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b323 : v 323 := u6x0 (d16256 v h) (neg2 b20) (neg2 b21) (neg2 b68) (neg2 b376) (neg2 b18)
  have b275 : ¬ v 275 := u4x1 (d15634 v h) b17 (neg2 b323) b444
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  exact u9x9 (d17612 v h) (neg2 b9) (neg2 b18) b393 b385 (neg2 b21) b59 (neg2 b376) (neg2 b378) (neg2 b20)

theorem d18638 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 193 ∨ v 179 ∨ ¬ v 102 ∨ v 303 ∨ v 351 ∨ v 29 ∨ v 21 ∨ v 79 ∨ v 508 ∨ ¬ v 172 ∨ v 263 ∨ ¬ v 58 ∨ ¬ v 27 ∨ v 443 ∨ v 444 ∨ v 19 ∨ v 5 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inl z))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b303 : ¬ v 303 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b263 : ¬ v 263 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b81 : v 81 := u14x1 (d18595 v h) b35 b29 (neg2 b102) b289 b337 b443 (neg2 b172) b263 (neg2 b27) b444 b19 (neg2 b6) b10
  have b192 : v 192 := u6x5 (d9844 v h) b79 (neg2 b75) b193 b194 b35
  have b38 : v 38 := u2x1 h.g11.c967 (neg2 b192)
  have b37 : ¬ v 37 := u13x0 (d18393 v h) (neg2 b38) b35 b179 b19 (neg2 b102) b79 b289 b337 b443 b5 b444 (neg2 b9)
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  exact u10x10 (d18158 v h) (neg2 b81) (neg2 b86) b352 b304 b37 b21 b303 b351 b508 b507

theorem d18639 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 68 ∨ ¬ v 58 ∨ v 443 ∨ v 444 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b27 : v 27 := u7x0 (d18623 v h) b443 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b20 : v 20 := u6x0 (d18601 v h) b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b19 : ¬ v 19 := u5x0 (d18524 v h) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b208 : v 208 := u10x0 (d18625 v h) b3 (neg2 b68) (neg2 b58) b443 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b173 : ¬ v 173 := u5x4 (d7213 v h) (neg2 b476) b443 (neg2 b208) b444
  have b263 : ¬ v 263 := u2x0 h.g14.c1245 (neg2 b94)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b508 : ¬ v 508 := u10x0 (d18627 v h) b3 (neg2 b68) (neg2 b58) b443 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b17 : ¬ v 17 := u9x0 (d18611 v h) b508 b3 b443 (neg2 b20) b444 b5 (neg2 b18) b10
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b21 : ¬ v 21 := u8x0 (d18637 v h) b17 (neg2 b68) (neg2 b58) (neg2 b20) b444 (neg2 b18) (neg2 b9)
  have b29 : ¬ v 29 := u11x1 (d18636 v h) b21 b3 (neg2 b68) (neg2 b58) b443 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b351 : ¬ v 351 := u3x0 h.g21.c1875 (neg2 b94) b29
  have b303 : ¬ v 303 := u3x0 h.g17.c1503 (neg2 b94) b29
  have b101 : ¬ v 101 := u4x1 (d14810 v h) b29 (neg2 b94) b242
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b154 : ¬ v 154 := u2x0 h.g9.c819 b99
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b93 : ¬ v 93 := u14x2 (d17902 v h) b19 (neg2 b27) b217 b219 b508 (neg2 b86) (neg2 b102) b289 b337 (neg2 b6) b444 (neg2 b58) b21
  have b193 : ¬ v 193 := u2x0 h.g11.c968 b93
  have b35 : v 35 := u20x0 (d18638 v h) b193 b179 (neg2 b102) b303 b351 b29 b21 b79 b508 (neg2 b172) b263 (neg2 b58) (neg2 b27) b443 b444 b19 b5 (neg2 b6) (neg2 b9)
  have b8 : ¬ v 8 := u4x1 h.g2.c238 (neg2 b6) (neg2 b35) (neg2 b36)
  have b26 : ¬ v 26 := u11x1 (d18596 v h) (neg2 b35) (neg2 b102) (neg2 b85) b508 b507 (neg2 b379) (neg2 b378) (neg2 b27) (neg2 b6) b10
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  exact u9x9 (d14553 v h) b78 (neg2 b35) b26 b34 b154 b159 (neg2 b27) (neg2 b62) b92

theorem d18640 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 68 ∨ ¬ v 58 ∨ v 443 ∨ v 444 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b3 : v 3 := u9x0 (d18639 v h) (neg2 b68) (neg2 b58) b443 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b555 : ¬ v 555 := u2x0 h.g32.c2827 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b27 : v 27 := u7x0 (d18623 v h) b443 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b20 : v 20 := u6x0 (d18601 v h) b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b612 : ¬ v 612 := u3x0 (d13544 v h) (neg2 b508) (neg2 b476)
  have b60 : ¬ v 60 := u3x1 h.g29.c2554 (neg2 b508) b34
  have b17 : v 17 := u9x1 (d18609 v h) (neg2 b58) (neg2 b508) b443 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b21 : ¬ v 21 := u6x1 (d18360 v h) (neg2 b508) (neg2 b20) (neg2 b68) b444 (neg2 b18)
  have b33 : ¬ v 33 := u4x2 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b36)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b329 : v 329 := u9x0 (d18380 v h) (neg2 b17) b8 (neg2 b3) b60 b81 (neg2 b20) (neg2 b58) (neg2 b378)
  have b386 : ¬ v 386 := u2x0 h.g23.c2080 (neg2 b329)
  have b586 : ¬ v 586 := u3x0 h.g36.c3157 (neg2 b329) b34
  have b614 : ¬ v 614 := u3x0 h.g39.c3454 (neg2 b329) b34
  have b558 : ¬ v 558 := u3x0 h.g33.c2860 (neg2 b329) b34
  have b102 : ¬ v 102 := u13x0 (d18618 v h) b614 b386 b8 b33 b612 b59 (neg2 b58) b443 (neg2 b20) b444 b5 (neg2 b18)
  have b254 : ¬ v 254 := u2x0 h.g14.c1219 b102
  have b259 : ¬ v 259 := u2x0 h.g14.c1233 b102
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b173 : ¬ v 173 := u5x4 (d10492 v h) b443 b444 (neg2 b243) (neg2 b508)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b258 : v 258 := u6x5 (d9888 v h) b81 (neg2 b73) b259 b21 b257
  have b23 : v 23 := u2x1 h.g14.c1232 (neg2 b258)
  have b39 : ¬ v 39 := u4x3 h.g4.c357 (neg2 b20) (neg2 b23) (neg2 b36)
  have b14 : ¬ v 14 := u4x1 h.g2.c174 (neg2 b3) (neg2 b17) (neg2 b23)
  have b65 : ¬ v 65 := u3x1 h.g29.c2558 (neg2 b508) b39
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b584 : ¬ v 584 := u2x0 h.g36.c3138 b65
  have b252 : v 252 := u6x4 (d9884 v h) b81 (neg2 b72) b254 b10 b253
  have b311 : v 311 := u5x0 (d10215 v h) b586 (neg2 b95) b584 b583
  have b12 : v 12 := u2x1 h.g14.c1215 (neg2 b252)
  have b88 : v 88 := u2x1 h.g14.c1213 (neg2 b252)
  have b30 : ¬ v 30 := u4x3 h.g2.c212 (neg2 b6) (neg2 b12) (neg2 b27)
  have b556 : v 556 := u6x3 (d10165 v h) b39 (neg2 b311) b558 b555 (neg2 b88)
  have b64 : ¬ v 64 := u3x1 h.g28.c2431 (neg2 b476) b30
  exact u2x2 h.g32.c2841 (neg2 b556) b64

theorem d18641 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ ¬ v 29 ∨ ¬ v 68 ∨ ¬ v 58 ∨ v 443 ∨ v 444 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b3 : v 3 := u9x0 (d18639 v h) (neg2 b68) (neg2 b58) b443 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b508 : ¬ v 508 := u9x0 (d18640 v h) (neg2 b68) (neg2 b58) b443 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b20 : v 20 := u6x0 (d18601 v h) b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b17 : ¬ v 17 := u11x0 (d18620 v h) b508 (neg2 b68) (neg2 b58) (neg2 b3) b443 (neg2 b20) b444 b5 (neg2 b18) (neg2 b9)
  have b21 : ¬ v 21 := u8x0 (d18637 v h) b17 (neg2 b68) (neg2 b58) (neg2 b20) b444 (neg2 b18) (neg2 b9)
  have b33 : v 33 := u7x0 (d17801 v h) b5 b508 b444 b21 (neg2 b58) b443
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b27 : v 27 := u7x0 (d18623 v h) b443 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b19 : ¬ v 19 := u5x0 (d18524 v h) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b95 : ¬ v 95 := u9x0 (d18333 v h) b35 b19 (neg2 b102) b79 b289 b337 b443 b444
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b193 : ¬ v 193 := u16x0 (d18404 v h) b21 b508 b19 (neg2 b27) b243 b79 b289 b337 b507 b575 b443 b5 (neg2 b29) b444 (neg2 b9)
  have b154 : ¬ v 154 := u2x0 h.g9.c819 b99
  have b93 : ¬ v 93 := u10x3 (d18257 v h) b35 b193 b19 (neg2 b102) b79 b289 b337 b443 b444
  have b192 : v 192 := u6x5 (d9844 v h) b79 (neg2 b75) b193 b194 b35
  have b78 : v 78 := u18x0 (d18403 v h) b21 (neg2 b3) b508 b19 (neg2 b27) (neg2 b20) b154 b243 b79 (neg2 b58) (neg2 b378) b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b88 : ¬ v 88 := u2x1 h.g11.c966 (neg2 b192)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b81 : v 81 := u18x1 (d18442 v h) b35 (neg2 b102) b252 (neg2 b27) b19 (neg2 b172) b79 b289 b337 (neg2 b377) b443 b59 b5 (neg2 b29) b444 (neg2 b6) b10
  have b254 : v 254 := u6x2 (d9885 v h) (neg2 b78) (neg2 b72) b10 b252 b253
  have b612 : ¬ v 612 := u2x0 h.g39.c3436 (neg2 b81)
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b40 : v 40 := u8x2 (d4989 v h) (neg2 b102) b35 b612 b508 b443 (neg2 b377) b444
  exact u4x4 h.g2.c231 (neg2 b3) (neg2 b16) (neg2 b33) (neg2 b40)

theorem d18642 (v : Nat → Prop) (h : Inputs v) : v 102 ∨ v 35 ∨ ¬ v 33 ∨ v 61 ∨ v 17 ∨ v 508 ∨ ¬ v 58 ∨ ¬ v 27 ∨ v 443 ∨ ¬ v 20 ∨ v 444 ∨ v 5 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : ¬ v 102 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b254 : ¬ v 254 := u2x0 h.g14.c1219 b102
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b173 : ¬ v 173 := u3x0 h.g10.c909 (neg2 b95) b35
  have b584 : v 584 := u13x0 (d18632 v h) b35 (neg2 b33) (neg2 b95) b61 b17 b508 (neg2 b58) b443 (neg2 b20) b444 b5 (neg2 b9)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b252 : v 252 := u6x2 (d18633 v h) (neg2 b584) b254 (neg2 b27) (neg2 b6) b10
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  exact u2x2 h.g14.c1213 (neg2 b252) b88

theorem d18643 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ ¬ v 58 ∨ v 443 ∨ v 444 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b27 : v 27 := u7x0 (d18623 v h) b443 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b20 : v 20 := u6x0 (d18601 v h) b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b19 : ¬ v 19 := u5x0 (d18524 v h) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b3 : v 3 := u9x0 (d18639 v h) (neg2 b68) (neg2 b58) b443 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b508 : ¬ v 508 := u9x0 (d18640 v h) (neg2 b68) (neg2 b58) b443 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b17 : ¬ v 17 := u11x0 (d18620 v h) b508 (neg2 b68) (neg2 b58) (neg2 b3) b443 (neg2 b20) b444 b5 (neg2 b18) (neg2 b9)
  have b61 : ¬ v 61 := u10x0 (d16482 v h) b19 b444 b17 (neg2 b20) b373 (neg2 b68) (neg2 b378) (neg2 b75) (neg2 b18)
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b21 : ¬ v 21 := u8x0 (d18637 v h) b17 (neg2 b68) (neg2 b58) (neg2 b20) b444 (neg2 b18) (neg2 b9)
  have b33 : v 33 := u7x0 (d17801 v h) b5 b508 b444 b21 (neg2 b58) b443
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b102 : v 102 := u14x0 (d18642 v h) b35 (neg2 b33) b61 b17 b508 (neg2 b58) (neg2 b27) b443 (neg2 b20) b444 b5 (neg2 b6) (neg2 b9)
  have b95 : ¬ v 95 := u9x0 (d18333 v h) b35 b19 (neg2 b102) b79 b289 b337 b443 b444
  have b29 : ¬ v 29 := u10x1 (d18641 v h) (neg2 b102) (neg2 b68) (neg2 b58) b443 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b263 : ¬ v 263 := u2x0 h.g14.c1244 b95
  have b208 : v 208 := u4x0 (d16465 v h) b207 b29 (neg2 b75)
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b173 : ¬ v 173 := u5x4 (d7213 v h) (neg2 b476) b443 (neg2 b208) b444
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b351 : ¬ v 351 := u3x0 h.g21.c1875 (neg2 b94) b29
  have b303 : ¬ v 303 := u3x0 h.g17.c1503 (neg2 b94) b29
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b193 : v 193 := u20x1 (d18638 v h) b35 b179 (neg2 b102) b303 b351 b29 b21 b79 b508 (neg2 b172) b263 (neg2 b58) (neg2 b27) b443 b444 b19 b5 (neg2 b6) (neg2 b9)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b93 : v 93 := u2x1 h.g11.c968 (neg2 b193)
  exact u9x9 (d17882 v h) b19 (neg2 b93) b35 (neg2 b86) (neg2 b102) b289 b337 b444 b443

theorem d18644 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ v 443 ∨ v 444 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b27 : v 27 := u7x0 (d18623 v h) b443 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b20 : v 20 := u6x0 (d18601 v h) b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b19 : ¬ v 19 := u5x0 (d18524 v h) b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b70 : ¬ v 70 := u2x0 (d18220 v h) b5
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b68 : ¬ v 68 := u8x0 (d18643 v h) (neg2 b58) b443 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b69 : v 69 := u4x2 (d10396 v h) (neg2 b62) b68 b70
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b508 : ¬ v 508 := u9x2 (d18609 v h) (neg2 b58) b17 b443 b444 b5 (neg2 b18) (neg2 b6) (neg2 b9)
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b576 : v 576 := u6x3 (d18236 v h) b17 b19 (neg2 b93) (neg2 b58) b444
  have b29 : v 29 := u4x2 (d16465 v h) b208 b207 (neg2 b75)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b31 : v 31 := u3x2 h.g28.c2432 (neg2 b476) (neg2 b65)
  have b35 : v 35 := u10x6 (d14155 v h) (neg2 b58) b444 b443 b339 b291 (neg2 b102) (neg2 b62) b5 (neg2 b84)
  have b39 : ¬ v 39 := u4x3 h.g5.c437 (neg2 b27) (neg2 b31) (neg2 b35)
  have b37 : ¬ v 37 := u4x3 h.g5.c435 (neg2 b27) (neg2 b29) (neg2 b35)
  have b612 : ¬ v 612 := u3x0 h.g39.c3443 (neg2 b65) b39
  exact u10x10 (d14012 v h) (neg2 b102) (neg2 b379) b508 b612 b34 b37 b10 b411 b507 b60

theorem d18645 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ ¬ v 52 ∨ ¬ v 39 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b36 : v 36 := u1x0 (d17653 v h) 
  exact u4x4 h.g6.c553 (neg2 b36) (neg2 b39) (neg2 b52) (neg2 b55)

theorem d18646 (v : Nat → Prop) (h : Inputs v) : ¬ v 28 ∨ ¬ v 39 ∨ ¬ v 31 := by
  apply Classical.byContradiction
  intro rejected
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b36 : v 36 := u1x0 (d17653 v h) 
  exact u4x4 h.g5.c441 (neg2 b28) (neg2 b31) (neg2 b36) (neg2 b39)

theorem d18647 (v : Nat → Prop) (h : Inputs v) : ¬ v 28 ∨ ¬ v 30 ∨ ¬ v 38 := by
  apply Classical.byContradiction
  intro rejected
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b36 : v 36 := u1x0 (d17653 v h) 
  exact u4x4 h.g5.c440 (neg2 b28) (neg2 b30) (neg2 b36) (neg2 b38)

theorem d18652 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 5 ∨ ¬ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b36 : v 36 := u1x0 (d17653 v h) 
  exact u4x4 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b35) (neg2 b36)

theorem d18653 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 7 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b36 : v 36 := u1x0 (d17653 v h) 
  exact u4x4 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b34) (neg2 b36)

theorem d18655 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b476 : v 476 := u1x0 (d17274 v h) 
  exact u3x3 h.g27.c2428 (neg2 b476) (neg2 b60) b26

theorem d18657 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 8 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b36 : v 36 := u1x0 (d17653 v h) 
  exact u4x4 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b35) (neg2 b36)

theorem d18658 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 33 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b36 : v 36 := u1x0 (d17653 v h) 
  exact u4x4 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b33) (neg2 b36)

theorem d18659 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr z)
  have b476 : v 476 := u1x0 (d17274 v h) 
  exact u3x3 h.g27.c2427 (neg2 b476) (neg2 b59) b25

theorem d18660 (v : Nat → Prop) (h : Inputs v) : ¬ v 552 ∨ v 28 := by
  apply Classical.byContradiction
  intro rejected
  have b552 : v 552 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr z)
  have b62 : v 62 := u1x0 (d17275 v h) 
  exact u3x3 h.g32.c2805 (neg2 b552) (neg2 b62) b28

theorem d18661 (v : Nat → Prop) (h : Inputs v) : ¬ v 608 ∨ v 28 := by
  apply Classical.byContradiction
  intro rejected
  have b608 : v 608 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr z)
  have b62 : v 62 := u1x0 (d17275 v h) 
  exact u3x3 h.g38.c3399 (neg2 b608) (neg2 b62) b28

theorem d18662 (v : Nat → Prop) (h : Inputs v) : ¬ v 580 ∨ v 28 := by
  apply Classical.byContradiction
  intro rejected
  have b580 : v 580 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr z)
  have b62 : v 62 := u1x0 (d17275 v h) 
  exact u3x3 h.g35.c3102 (neg2 b580) (neg2 b62) b28

theorem d18664 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 40 ∨ ¬ v 15 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b36 : v 36 := u1x0 (d17653 v h) 
  exact u4x4 h.g1.c106 (neg2 b7) (neg2 b15) (neg2 b36) (neg2 b40)

theorem d18666 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 40 ∨ ¬ v 20 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b36 : v 36 := u1x0 (d17653 v h) 
  exact u4x4 h.g4.c358 (neg2 b20) (neg2 b24) (neg2 b36) (neg2 b40)

theorem d18667 (v : Nat → Prop) (h : Inputs v) : ¬ v 37 ∨ ¬ v 21 ∨ ¬ v 20 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b36 : v 36 := u1x0 (d17653 v h) 
  exact u4x4 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36) (neg2 b37)

theorem d18668 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ ¬ v 8 ∨ ¬ v 38 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b36 : v 36 := u1x0 (d17653 v h) 
  exact u4x4 h.g3.c244 (neg2 b8) (neg2 b12) (neg2 b36) (neg2 b38)

theorem d18669 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 44 ∨ ¬ v 35 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b36 : v 36 := u1x0 (d17653 v h) 
  exact u4x4 h.g6.c518 (neg2 b35) (neg2 b36) (neg2 b43) (neg2 b44)

theorem d18670 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 52 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b36 : v 36 := u1x0 (d17653 v h) 
  exact u4x4 h.g6.c535 (neg2 b33) (neg2 b36) (neg2 b49) (neg2 b52)

theorem d18671 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 38 ∨ ¬ v 20 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b36 : v 36 := u1x0 (d17653 v h) 
  exact u4x4 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36) (neg2 b38)

end Cached8101.AsymSevenEight
