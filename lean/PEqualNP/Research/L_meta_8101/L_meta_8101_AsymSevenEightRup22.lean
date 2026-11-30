import PEqualNP.Research.L_meta_8101.L_meta_8101_AsymSevenEightRup21

namespace Cached8101.AsymSevenEight

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d12657 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ v 540 ∨ ¬ v 373 ∨ v 546 ∨ v 578 ∨ v 542 ∨ v 543 ∨ v 575 ∨ v 19 ∨ ¬ v 6 ∨ v 544 ∨ v 539 ∨ ¬ v 85 ∨ ¬ v 93 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inl z))
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b546 : ¬ v 546 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b542 : ¬ v 542 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b5 : v 5 := u3x2 h.g23.c2050 (neg2 b373) (neg2 b61)
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b13 : v 13 := u6x0 (d10131 v h) (neg2 b311) b542 b540 b539 (neg2 b84)
  have b14 : v 14 := u6x0 (d10137 v h) (neg2 b311) b546 b544 b543 (neg2 b85)
  exact u4x4 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6) (neg2 b14)

theorem d12658 (v : Nat → Prop) (h : Inputs v) : ¬ v 65 ∨ ¬ v 5 ∨ ¬ v 373 ∨ v 413 ∨ v 414 ∨ v 411 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b13 : v 13 := u3x2 h.g23.c2054 (neg2 b373) (neg2 b65)
  have b14 : v 14 := u5x1 (d10420 v h) (neg2 b65) b414 b413 b411
  exact u4x4 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6) (neg2 b14)

theorem d12659 (v : Nat → Prop) (h : Inputs v) : ¬ v 341 ∨ v 475 ∨ v 476 ∨ ¬ v 378 ∨ v 7 ∨ v 19 ∨ ¬ v 6 ∨ v 8 ∨ v 544 ∨ v 4 ∨ v 1 ∨ ¬ v 137 ∨ v 20 ∨ ¬ v 93 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inl z))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b458 : ¬ v 458 := u2x0 h.g27.c2354 (neg2 b341)
  have b375 : ¬ v 375 := u3x0 h.g23.c2067 (neg2 b341) b7
  have b542 : ¬ v 542 := u3x0 h.g31.c2698 (neg2 b341) b7
  have b578 : ¬ v 578 := u3x0 h.g35.c3077 (neg2 b341) b20
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b546 : ¬ v 546 := u3x0 h.g31.c2739 (neg2 b341) b8
  have b281 : ¬ v 281 := u6x0 (d10140 v h) b4 b546 b544 b543 (neg2 b85)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b374 : ¬ v 374 := u5x2 (d10501 v h) b414 b413 (neg2 b69) (neg2 b137)
  have b373 : v 373 := u5x4 (d10305 v h) b7 (neg2 b378) b374 b375
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b540 : ¬ v 540 := u3x0 h.g31.c2679 (neg2 b59) b1
  have b61 : ¬ v 61 := u15x0 (d12657 v h) b540 (neg2 b373) b546 b578 b542 b543 b575 b19 (neg2 b6) b544 b539 (neg2 b85) (neg2 b93) (neg2 b84)
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b457 : v 457 := u5x3 (d9932 v h) b61 (neg2 b378) b20 b458
  have b287 : v 287 := u2x1 h.g26.c2350 (neg2 b457)
  have b5 : v 5 := u6x0 (d10129 v h) (neg2 b287) b542 b540 b539 (neg2 b84)
  have b65 : ¬ v 65 := u7x0 (d12658 v h) (neg2 b5) (neg2 b373) b413 b414 b411 (neg2 b6)
  have b576 : v 576 := u8x4 (d6887 v h) (neg2 b378) (neg2 b93) b475 b444 b476 b19 b20
  exact u2x2 h.g35.c3056 (neg2 b576) b65

theorem d12660 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ v 7 ∨ ¬ v 6 ∨ v 8 ∨ ¬ v 17 ∨ v 509 ∨ ¬ v 137 ∨ ¬ v 2 ∨ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b173 : v 173 := u13x0 (d12654 v h) b62 b7 b19 (neg2 b6) b1 (neg2 b137) (neg2 b2) b20 (neg2 b93) (neg2 b18) (neg2 b60) (neg2 b69)
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b508 : ¬ v 508 := u6x2 (d10511 v h) b476 b475 b208 b207 b206
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b341 : ¬ v 341 := u15x0 (d12659 v h) b475 b476 (neg2 b378) b7 b19 (neg2 b6) b8 b544 b4 b1 (neg2 b137) b20 (neg2 b93) (neg2 b69)
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b546 : v 546 := u6x2 (d10136 v h) b8 (neg2 b293) b544 b543 (neg2 b85)
  have b10 : v 10 := u3x2 h.g31.c2740 (neg2 b546) (neg2 b347)
  have b21 : ¬ v 21 := u4x3 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b17)
  have b444 : v 444 := u5x4 (d10345 v h) b21 (neg2 b347) b445 b443
  have b578 : ¬ v 578 := u3x0 h.g35.c3078 (neg2 b347) b21
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b576 : v 576 := u6x2 (d10201 v h) (neg2 b293) b20 b578 b575 (neg2 b93)
  exact u3x3 h.g35.c3060 (neg2 b576) (neg2 b61) b19

theorem d12661 (v : Nat → Prop) (h : Inputs v) : ¬ v 346 ∨ v 207 ∨ v 208 ∨ v 242 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b346 : v 346 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inl z))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b104 : v 104 := u2x1 h.g20.c1833 (neg2 b346)
  have b28 : v 28 := u3x2 h.g21.c1837 (neg2 b346) (neg2 b101)
  have b53 : v 53 := u5x1 (d10002 v h) (neg2 b104) b243 b242 b241
  have b52 : v 52 := u5x0 (d10315 v h) (neg2 b104) b208 b207 b206
  exact u4x4 h.g5.c495 (neg2 b28) (neg2 b29) (neg2 b52) (neg2 b53)

theorem d12662 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 6 ∨ v 8 ∨ ¬ v 17 ∨ v 509 ∨ ¬ v 137 ∨ ¬ v 2 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b87 : ¬ v 87 := u5x0 (d6976 v h) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b18)
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b20 : ¬ v 20 := u6x0 (d12640 v h) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b614 : ¬ v 614 := u13x0 (d12652 v h) b7 (neg2 b6) b8 (neg2 b17) b509 (neg2 b137) (neg2 b2) b20 (neg2 b93) (neg2 b18) (neg2 b60) (neg2 b69)
  have b62 : v 62 := u13x0 (d12660 v h) b7 (neg2 b6) b8 (neg2 b17) b509 (neg2 b137) (neg2 b2) b20 (neg2 b93) (neg2 b18) (neg2 b60) (neg2 b69)
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b293 : ¬ v 293 := u7x4 (d10032 v h) b8 (neg2 b85) b298 b295 b297 b294
  have b475 : ¬ v 475 := u12x0 (d12651 v h) b444 b339 b291 b19 (neg2 b6) b207 (neg2 b3) b208 b20 (neg2 b60) b206
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b341 : ¬ v 341 := u7x4 (d10088 v h) b8 (neg2 b85) b342 b343 b345 b346
  have b476 : v 476 := u4x2 (d10359 v h) b341 b477 b475
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b25 : ¬ v 25 := u4x2 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b26)
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b32 : ¬ v 32 := u4x3 h.g3.c321 (neg2 b18) (neg2 b24) (neg2 b26)
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b409 : ¬ v 409 := u2x0 h.g24.c2143 (neg2 b317)
  have b542 : v 542 := u6x2 (d10134 v h) b15 (neg2 b317) b540 b539 (neg2 b84)
  have b410 : v 410 := u5x3 (d9726 v h) b59 (neg2 b382) b409 b15
  have b323 : ¬ v 323 := u3x1 h.g31.c2695 (neg2 b542) b1
  exact u2x2 h.g24.c2145 (neg2 b410) b323

theorem d12663 (v : Nat → Prop) (h : Inputs v) : ¬ v 614 ∨ v 477 ∨ v 62 ∨ v 34 ∨ v 339 ∨ v 291 ∨ ¬ v 6 ∨ v 8 ∨ ¬ v 17 ∨ v 509 ∨ ¬ v 137 ∨ ¬ v 2 ∨ v 208 ∨ v 20 ∨ v 223 ∨ ¬ v 18 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b223 : ¬ v 223 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b87 : ¬ v 87 := u5x0 (d6976 v h) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b18)
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b329 : ¬ v 329 := u3x1 h.g39.c3454 (neg2 b614) b34
  have b173 : ¬ v 173 := u11x0 (d12649 v h) b62 (neg2 b614) b8 b544 b509 (neg2 b29) b207 (neg2 b85) b208 b206
  have b475 : v 475 := u9x0 (d12646 v h) b477 b476 (neg2 b614) b509 (neg2 b29) b207 b208 b206
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b80 : ¬ v 80 := u2x1 h.g27.c2414 (neg2 b475)
  have b444 : v 444 := u12x1 (d12651 v h) (neg2 b475) b339 b291 b19 (neg2 b6) b207 (neg2 b3) b208 b20 (neg2 b60) b206
  have b375 : ¬ v 375 := u4x0 (d12480 v h) (neg2 b137) (neg2 b69) b414
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b374 : ¬ v 374 := u4x2 h.g40.c3602 (neg2 b69) (neg2 b172) (neg2 b444)
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b382 : ¬ v 382 := u5x1 (d10308 v h) b15 b374 b375 b373
  have b66 : ¬ v 66 := u7x1 (d11607 v h) (neg2 b365) b411 b16 b543 b4 (neg2 b85)
  exact u2x2 h.g37.c3247 b382 b66

theorem d12664 (v : Nat → Prop) (h : Inputs v) : ¬ v 341 ∨ ¬ v 317 ∨ ¬ v 378 ∨ v 19 ∨ v 8 ∨ v 544 ∨ ¬ v 17 ∨ ¬ v 3 ∨ ¬ v 85 ∨ v 20 ∨ ¬ v 93 := by
  apply Classical.byContradiction
  intro rejected
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b317 : v 317 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b578 : ¬ v 578 := u3x0 h.g35.c3077 (neg2 b341) b20
  have b546 : ¬ v 546 := u3x0 h.g31.c2739 (neg2 b341) b8
  have b16 : v 16 := u6x1 (d10138 v h) (neg2 b317) b546 b544 b543 (neg2 b85)
  have b24 : ¬ v 24 := u4x3 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b17)
  have b445 : ¬ v 445 := u3x0 h.g26.c2315 (neg2 b317) b24
  have b576 : v 576 := u6x2 (d10205 v h) b24 (neg2 b317) b578 b575 (neg2 b93)
  have b444 : v 444 := u5x4 (d10346 v h) (neg2 b341) b20 b445 b443
  have b61 : ¬ v 61 := u3x1 h.g35.c3060 (neg2 b576) b19
  exact u2x2 h.g26.c2299 (neg2 b444) b61

theorem d12665 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ v 62 ∨ v 34 ∨ ¬ v 6 ∨ v 8 ∨ ¬ v 17 ∨ v 509 ∨ ¬ v 137 ∨ ¬ v 2 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b87 : ¬ v 87 := u5x0 (d6976 v h) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b18)
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b20 : ¬ v 20 := u6x0 (d12640 v h) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b614 : ¬ v 614 := u18x0 (d12663 v h) b477 b62 b34 b339 b291 (neg2 b6) b8 (neg2 b17) b509 (neg2 b137) (neg2 b2) b208 b20 b223 (neg2 b18) (neg2 b60) (neg2 b69)
  have b281 : ¬ v 281 := u5x0 (d10278 v h) b34 b614 b612 (neg2 b102)
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b341 : ¬ v 341 := u11x0 (d12664 v h) (neg2 b317) (neg2 b378) b19 b8 b544 (neg2 b17) (neg2 b3) (neg2 b85) b20 (neg2 b93)
  have b475 : v 475 := u4x3 (d10359 v h) b341 b477 b476
  have b80 : ¬ v 80 := u2x1 h.g27.c2414 (neg2 b475)
  have b173 : ¬ v 173 := u5x1 (d12120 v h) (neg2 b475) b206 b208 b207
  have b444 : v 444 := u12x1 (d12651 v h) (neg2 b475) b339 b291 b19 (neg2 b6) b207 (neg2 b3) b208 b20 (neg2 b60) b206
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b374 : ¬ v 374 := u4x2 h.g40.c3602 (neg2 b69) (neg2 b172) (neg2 b444)
  have b375 : ¬ v 375 := u4x2 h.g40.c3603 (neg2 b69) (neg2 b172) (neg2 b444)
  have b414 : ¬ v 414 := u4x2 h.g41.c3723 (neg2 b137) (neg2 b172) (neg2 b444)
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b382 : ¬ v 382 := u5x1 (d10308 v h) b15 b374 b375 b373
  have b66 : ¬ v 66 := u5x0 (d10421 v h) b16 b414 b413 b411
  exact u2x2 h.g37.c3247 b382 b66

theorem d12666 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ v 34 ∨ ¬ v 6 ∨ v 8 ∨ ¬ v 17 ∨ v 509 ∨ ¬ v 137 ∨ ¬ v 2 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b20 : ¬ v 20 := u6x0 (d12640 v h) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b477 : v 477 := u14x0 (d12665 v h) b62 b34 (neg2 b6) b8 (neg2 b17) b509 (neg2 b137) (neg2 b2) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b507 : ¬ v 507 := u5x0 (d10316 v h) (neg2 b477) b208 b207 b206
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b546 : v 546 := u6x2 (d10136 v h) b8 (neg2 b293) b544 b543 (neg2 b85)
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b10 : v 10 := u3x2 h.g31.c2740 (neg2 b546) (neg2 b347)
  have b21 : ¬ v 21 := u4x3 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b17)
  have b444 : v 444 := u5x4 (d10345 v h) b21 (neg2 b347) b445 b443
  have b578 : ¬ v 578 := u3x0 h.g35.c3078 (neg2 b347) b21
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b576 : v 576 := u6x2 (d10201 v h) (neg2 b293) b20 b578 b575 (neg2 b93)
  exact u3x3 h.g35.c3060 (neg2 b576) (neg2 b61) b19

theorem d12667 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 8 ∨ ¬ v 17 ∨ v 509 ∨ ¬ v 137 ∨ ¬ v 36 ∨ ¬ v 2 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b87 : ¬ v 87 := u5x0 (d6976 v h) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b18)
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b20 : ¬ v 20 := u6x0 (d12640 v h) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b72 : v 72 := u2x0 h.g8.c729 (neg2 b60)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b7 : v 7 := u12x0 (d12662 v h) (neg2 b6) b8 (neg2 b17) b509 (neg2 b137) (neg2 b2) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b62 : v 62 := u13x0 (d12666 v h) b34 (neg2 b6) b8 (neg2 b17) b509 (neg2 b137) (neg2 b2) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b293 : ¬ v 293 := u7x4 (d10032 v h) b8 (neg2 b85) b298 b295 b297 b294
  have b341 : ¬ v 341 := u7x4 (d10088 v h) b8 (neg2 b85) b342 b343 b345 b346
  have b475 : ¬ v 475 := u12x0 (d12651 v h) b444 b339 b291 b19 (neg2 b6) b207 (neg2 b3) b208 b20 (neg2 b60) b206
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b507 : ¬ v 507 := u5x1 (d12046 v h) b475 b207 b206 b208
  have b476 : v 476 := u4x2 (d10359 v h) b341 b477 b475
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b28 : ¬ v 28 := u4x3 h.g0.c65 (neg2 b2) (neg2 b7) (neg2 b26)
  have b25 : ¬ v 25 := u4x2 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b26)
  have b375 : ¬ v 375 := u4x0 (d12480 v h) (neg2 b137) (neg2 b69) b414
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b608 : ¬ v 608 := u3x0 h.g38.c3399 (neg2 b62) b28
  have b580 : ¬ v 580 := u3x0 h.g35.c3102 (neg2 b62) b28
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b32 : ¬ v 32 := u4x3 h.g3.c321 (neg2 b18) (neg2 b24) (neg2 b26)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b218 : v 218 := u6x2 (d9860 v h) b80 (neg2 b72) b219 b8 b217
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b94 : v 94 := u2x1 h.g12.c1078 (neg2 b218)
  have b374 : v 374 := u5x2 (d10308 v h) b15 (neg2 b382) b375 b373
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b582 : v 582 := u5x2 (d10483 v h) b25 (neg2 b275) (neg2 b94) b580
  have b610 : v 610 := u5x2 (d10488 v h) b25 (neg2 b275) b608 (neg2 b101)
  have b365 : ¬ v 365 := u3x1 h.g35.c3121 (neg2 b582) b32
  exact u2x2 h.g38.c3411 (neg2 b610) b365

theorem d12668 (v : Nat → Prop) (h : Inputs v) : ¬ v 341 ∨ ¬ v 378 ∨ v 6 ∨ v 8 ∨ v 544 ∨ v 4 ∨ ¬ v 85 ∨ v 20 := by
  apply Classical.byContradiction
  intro rejected
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b458 : ¬ v 458 := u2x0 h.g27.c2354 (neg2 b341)
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b546 : ¬ v 546 := u3x0 h.g31.c2739 (neg2 b341) b8
  have b281 : ¬ v 281 := u6x0 (d10140 v h) b4 b546 b544 b543 (neg2 b85)
  have b287 : ¬ v 287 := u6x1 (d10141 v h) b6 b546 b544 b543 (neg2 b85)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b457 : ¬ v 457 := u2x0 h.g26.c2350 b287
  have b61 : ¬ v 61 := u5x0 (d10427 v h) b6 b414 b413 b411
  exact u5x5 (d9932 v h) b61 (neg2 b378) b20 b457 b458

theorem d12669 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ v 475 ∨ v 6 ∨ v 8 ∨ v 544 ∨ v 4 ∨ ¬ v 85 ∨ v 20 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b341 : ¬ v 341 := u8x0 (d12668 v h) (neg2 b378) b6 b8 b544 b4 (neg2 b85) b20
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b457 : ¬ v 457 := u2x0 h.g27.c2351 (neg2 b293)
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b546 : v 546 := u6x2 (d10136 v h) b8 (neg2 b293) b544 b543 (neg2 b85)
  have b329 : ¬ v 329 := u3x1 h.g31.c2737 (neg2 b546) b4
  have b335 : ¬ v 335 := u3x1 h.g31.c2738 (neg2 b546) b6
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b458 : ¬ v 458 := u2x0 h.g27.c2353 b335
  have b61 : ¬ v 61 := u5x0 (d10427 v h) b6 b414 b413 b411
  exact u5x5 (d9932 v h) b61 (neg2 b378) b20 b457 b458

theorem d12670 (v : Nat → Prop) (h : Inputs v) : ¬ v 365 ∨ v 540 ∨ ¬ v 382 ∨ v 15 ∨ v 59 ∨ v 1 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b365 : v 365 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inl z))
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b410 : ¬ v 410 := u2x0 h.g24.c2146 (neg2 b365)
  have b542 : ¬ v 542 := u3x0 h.g31.c2701 (neg2 b365) b15
  have b409 : v 409 := u5x2 (d9726 v h) b59 (neg2 b382) b410 b15
  have b275 : ¬ v 275 := u5x0 (d8416 v h) b542 b1 b540 (neg2 b84)
  exact u2x2 h.g24.c2142 (neg2 b409) b275

theorem d12671 (v : Nat → Prop) (h : Inputs v) : ¬ v 317 ∨ v 321 ∨ v 543 ∨ v 373 ∨ v 16 ∨ v 544 ∨ ¬ v 17 ∨ ¬ v 137 ∨ ¬ v 18 ∨ v 318 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b317 : v 317 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b321 : ¬ v 321 := fun z => rejected (Or.inr (Or.inl z))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b318 : ¬ v 318 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b413 : ¬ v 413 := u3x0 h.g24.c2189 (neg2 b317) b16
  have b546 : v 546 := u6x2 (d10138 v h) (neg2 b317) b16 b544 b543 (neg2 b85)
  have b414 : v 414 := u10x1 (d12521 v h) (neg2 b137) b321 b413 (neg2 b317) b373 (neg2 b17) (neg2 b18) b318 (neg2 b69)
  have b329 : ¬ v 329 := u3x1 h.g31.c2737 (neg2 b546) b4
  exact u2x2 h.g24.c2190 (neg2 b414) b329

theorem d12672 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 17 ∨ v 509 ∨ ¬ v 137 ∨ ¬ v 36 ∨ ¬ v 2 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b87 : ¬ v 87 := u5x0 (d6976 v h) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b18)
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b20 : ¬ v 20 := u6x0 (d12640 v h) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b318 : ¬ v 318 := u2x0 h.g18.c1608 (neg2 b60)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b72 : v 72 := u2x0 h.g8.c729 (neg2 b60)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b6 : ¬ v 6 := u12x0 (d12667 v h) b8 (neg2 b17) b509 (neg2 b137) (neg2 b36) (neg2 b2) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b62 : v 62 := u8x0 (d12669 v h) b475 b6 b8 b544 b4 (neg2 b85) b20
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b293 : ¬ v 293 := u7x4 (d10032 v h) b8 (neg2 b85) b298 b295 b297 b294
  have b341 : ¬ v 341 := u7x4 (d10088 v h) b8 (neg2 b85) b342 b343 b345 b346
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b476 : v 476 := u4x2 (d10359 v h) b341 b477 b475
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b25 : ¬ v 25 := u4x2 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b26)
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b32 : ¬ v 32 := u4x3 h.g3.c321 (neg2 b18) (neg2 b24) (neg2 b26)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b218 : v 218 := u6x2 (d9860 v h) b80 (neg2 b72) b219 b8 b217
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b94 : v 94 := u2x1 h.g12.c1078 (neg2 b218)
  have b543 : ¬ v 543 := u3x0 h.g31.c2717 (neg2 b382) b16
  have b411 : ¬ v 411 := u3x0 h.g24.c2172 (neg2 b382) b16
  have b321 : ¬ v 321 := u3x0 h.g18.c1640 (neg2 b94) b32
  have b317 : ¬ v 317 := u11x0 (d12671 v h) b321 b543 b373 b16 b544 (neg2 b17) (neg2 b137) (neg2 b18) b318 (neg2 b69)
  have b614 : v 614 := u4x1 (d10271 v h) b317 b612 (neg2 b102)
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b546 : ¬ v 546 := u3x0 h.g31.c2742 (neg2 b365) b16
  have b414 : ¬ v 414 := u3x0 h.g25.c2197 (neg2 b365) b16
  have b281 : ¬ v 281 := u6x0 (d10140 v h) b4 b546 b544 b543 (neg2 b85)
  have b413 : v 413 := u5x3 (d10422 v h) (neg2 b62) b8 b414 b411
  exact u2x2 h.g24.c2182 (neg2 b413) b281

theorem d12673 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ v 578 ∨ v 542 ∨ v 614 ∨ v 410 ∨ v 19 ∨ v 35 ∨ v 575 ∨ v 1 ∨ ¬ v 2 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inl z))
  have b542 : ¬ v 542 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b410 : ¬ v 410 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b15 : v 15 := u7x2 (d11549 v h) (neg2 b317) b410 b1 b542 (neg2 b84) b539
  have b24 : v 24 := u6x0 (d10205 v h) (neg2 b317) b576 b578 b575 (neg2 b93)
  exact u4x4 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18) (neg2 b24)

theorem d12674 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ v 7 ∨ v 35 ∨ ¬ v 6 ∨ v 62 ∨ v 33 ∨ ¬ v 17 ∨ v 509 ∨ ¬ v 137 ∨ ¬ v 2 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b20 : ¬ v 20 := u6x0 (d12640 v h) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b173 : v 173 := u13x0 (d12654 v h) b62 b7 b19 (neg2 b6) b1 (neg2 b137) (neg2 b2) b20 (neg2 b93) (neg2 b18) (neg2 b60) (neg2 b69)
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b508 : ¬ v 508 := u6x2 (d10511 v h) b476 b475 b208 b207 b206
  have b335 : ¬ v 335 := u5x1 (d10121 v h) b35 b509 b508 b507
  have b458 : ¬ v 458 := u2x0 h.g27.c2353 b335
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b410 : ¬ v 410 := u2x0 h.g24.c2145 b323
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b89 : ¬ v 89 := u5x0 (d11592 v h) (neg2 b137) (neg2 b69) (neg2 b18) (neg2 b17)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b288 : ¬ v 288 := u2x0 h.g16.c1381 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b614 : ¬ v 614 := u9x3 (d12646 v h) b475 b477 b476 b509 (neg2 b29) b207 b208 b206
  have b542 : ¬ v 542 := u3x0 h.g31.c2698 (neg2 b341) b7
  have b578 : ¬ v 578 := u3x0 h.g35.c3077 (neg2 b341) b20
  have b343 : v 343 := u7x3 (d10086 v h) b7 (neg2 b84) b342 (neg2 b341) b345 b346
  have b83 : v 83 := u2x1 h.g20.c1811 (neg2 b343)
  have b377 : v 377 := u2x0 h.g26.c2282 (neg2 b83)
  have b61 : ¬ v 61 := u14x0 (d12673 v h) b578 b542 b614 b410 b19 b35 b575 b1 (neg2 b2) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b84)
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b457 : v 457 := u5x3 (d9932 v h) b61 (neg2 b378) b20 b458
  have b576 : v 576 := u8x3 (d5982 v h) (neg2 b341) b20 (neg2 b93) b444 b443 b575 b19
  have b287 : v 287 := u2x1 h.g26.c2350 (neg2 b457)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b389 : ¬ v 389 := u2x0 h.g23.c2088 (neg2 b287)
  have b289 : v 289 := u6x3 (d10021 v h) b89 b292 b291 b288 (neg2 b287)
  have b612 : v 612 := u5x3 (d10273 v h) b35 (neg2 b287) b614 (neg2 b102)
  have b81 : ¬ v 81 := u3x1 h.g16.c1400 (neg2 b289) b35
  have b59 : ¬ v 59 := u3x1 h.g39.c3437 (neg2 b612) b33
  have b5 : ¬ v 5 := u12x4 (d4296 v h) b95 (neg2 b6) (neg2 b3) b252 b247 (neg2 b2) (neg2 b18) (neg2 b17) b257 b81 (neg2 b65)
  exact u5x5 (d9716 v h) b59 (neg2 b377) b390 b5 b389

theorem d12675 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 35 ∨ ¬ v 6 ∨ v 62 ∨ v 33 ∨ ¬ v 8 ∨ ¬ v 17 ∨ v 509 ∨ ¬ v 137 ∨ ¬ v 2 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b20 : ¬ v 20 := u6x0 (d12640 v h) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b173 : v 173 := u13x0 (d12654 v h) b62 b7 b19 (neg2 b6) b1 (neg2 b137) (neg2 b2) b20 (neg2 b93) (neg2 b18) (neg2 b60) (neg2 b69)
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b508 : ¬ v 508 := u6x2 (d10511 v h) b476 b475 b208 b207 b206
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b335 : ¬ v 335 := u5x1 (d10121 v h) b35 b509 b508 b507
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b458 : ¬ v 458 := u2x0 h.g27.c2353 b335
  have b477 : v 477 := u15x0 (d12674 v h) b7 b35 (neg2 b6) b62 b33 (neg2 b17) b509 (neg2 b137) (neg2 b2) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b457 : ¬ v 457 := u2x0 h.g27.c2351 (neg2 b293)
  have b295 : v 295 := u7x3 (d10030 v h) b7 (neg2 b84) b298 (neg2 b293) b297 b294
  have b374 : ¬ v 374 := u3x0 h.g23.c2059 (neg2 b293) b7
  have b59 : v 59 := u5x0 (d9718 v h) (neg2 b378) b393 b394 b7
  have b61 : v 61 := u5x0 (d9932 v h) (neg2 b378) b20 b457 b458
  have b82 : v 82 := u2x1 h.g16.c1439 (neg2 b295)
  have b373 : v 373 := u5x4 (d10305 v h) b7 (neg2 b378) b374 b375
  have b540 : ¬ v 540 := u3x0 h.g31.c2679 (neg2 b59) b1
  have b5 : v 5 := u3x2 h.g23.c2050 (neg2 b373) (neg2 b61)
  have b9 : ¬ v 9 := u5x0 (d6091 v h) (neg2 b8) (neg2 b2) (neg2 b5) (neg2 b3)
  exact u13x13 (d11684 v h) (neg2 b347) b9 (neg2 b82) (neg2 b5) b540 (neg2 b3) (neg2 b6) (neg2 b2) (neg2 b84) (neg2 b18) b1 (neg2 b17) (neg2 b61)

theorem d12676 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ v 458 ∨ v 390 ∨ v 475 ∨ v 612 ∨ v 5 ∨ v 35 ∨ v 62 ∨ v 33 ∨ v 90 ∨ v 509 ∨ v 346 ∨ ¬ v 29 ∨ v 207 ∨ v 208 ∨ v 345 ∨ v 20 ∨ ¬ v 102 ∨ v 342 ∨ v 206 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b458 : ¬ v 458 := fun z => rejected (Or.inr (Or.inl z))
  have b390 : ¬ v 390 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b346 : ¬ v 346 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b614 : ¬ v 614 := u9x3 (d12646 v h) b475 b477 b476 b509 (neg2 b29) b207 b208 b206
  have b343 : v 343 := u6x2 (d10084 v h) b90 b342 (neg2 b341) b345 b346
  have b275 : ¬ v 275 := u5x0 (d10274 v h) b33 b614 b612 (neg2 b102)
  have b287 : ¬ v 287 := u5x1 (d10273 v h) b35 b614 b612 (neg2 b102)
  have b83 : v 83 := u2x1 h.g20.c1811 (neg2 b343)
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b457 : ¬ v 457 := u2x0 h.g26.c2350 b287
  have b377 : v 377 := u2x0 h.g26.c2282 (neg2 b83)
  have b61 : ¬ v 61 := u5x0 (d9717 v h) (neg2 b377) b390 b5 b389
  exact u5x5 (d9932 v h) b61 (neg2 b378) b20 b457 b458

theorem d12677 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 62 ∨ ¬ v 17 ∨ v 509 ∨ ¬ v 137 ∨ ¬ v 36 ∨ ¬ v 2 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b20 : ¬ v 20 := u6x0 (d12640 v h) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : v 8 := u11x0 (d12672 v h) (neg2 b17) b509 (neg2 b137) (neg2 b36) (neg2 b2) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b90 : ¬ v 90 := u5x0 (d11611 v h) (neg2 b69) (neg2 b137) (neg2 b17) (neg2 b18)
  have b89 : ¬ v 89 := u5x0 (d11592 v h) (neg2 b137) (neg2 b69) (neg2 b18) (neg2 b17)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b100 : ¬ v 100 := u5x0 (d10322 v h) b20 b208 b207 b206
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b7 : v 7 := u15x0 (d12675 v h) b35 (neg2 b6) b62 b33 (neg2 b8) (neg2 b17) b509 (neg2 b137) (neg2 b2) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b5 : ¬ v 5 := u4x0 h.g0.c14 (neg2 b7) (neg2 b6) (neg2 b8)
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b172 : ¬ v 172 := u3x0 h.g10.c899 (neg2 b84) b5
  have b173 : v 173 := u3x2 (d10333 v h) b5 b172
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b335 : ¬ v 335 := u5x1 (d10121 v h) b35 b509 b508 b507
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b458 : ¬ v 458 := u2x0 h.g27.c2353 b335
  have b477 : v 477 := u20x0 (d12676 v h) b458 b390 b475 b612 b5 b35 b62 b33 b90 b509 b346 (neg2 b29) b207 b208 b345 b20 (neg2 b102) b342 b206
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b457 : ¬ v 457 := u2x0 h.g27.c2351 (neg2 b293)
  have b295 : v 295 := u6x2 (d10028 v h) b89 b298 (neg2 b293) b297 b294
  have b61 : v 61 := u5x0 (d9932 v h) (neg2 b378) b20 b457 b458
  have b79 : ¬ v 79 := u3x1 h.g16.c1443 (neg2 b295) b20
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b178 : v 178 := u6x5 (d9832 v h) b79 (neg2 b57) b179 b177 b5
  have b578 : v 578 := u6x3 (d10201 v h) (neg2 b293) b20 b576 b575 (neg2 b93)
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b39 : ¬ v 39 := u4x3 h.g1.c105 (neg2 b7) (neg2 b13) (neg2 b36)
  exact u5x5 (d10125 v h) b39 (neg2 b359) b509 b508 b507

theorem d12678 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ v 19 ∨ v 39 ∨ v 578 ∨ v 542 ∨ v 614 ∨ v 7 ∨ v 410 ∨ v 475 ∨ v 575 ∨ v 476 ∨ ¬ v 378 ∨ v 33 ∨ v 1 ∨ ¬ v 2 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b542 : ¬ v 542 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b410 : ¬ v 410 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b35 : v 35 := u14x6 (d12673 v h) (neg2 b61) b578 b542 b614 b410 b19 b575 b1 (neg2 b2) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b84)
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b612 : v 612 := u5x3 (d10277 v h) b39 (neg2 b311) b614 (neg2 b102)
  have b34 : v 34 := u3x2 h.g39.c3438 (neg2 b612) (neg2 b60)
  have b59 : ¬ v 59 := u3x1 h.g39.c3437 (neg2 b612) b33
  have b5 : ¬ v 5 := u4x1 h.g1.c92 (neg2 b2) (neg2 b34) (neg2 b35)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b540 : ¬ v 540 := u3x0 h.g31.c2681 (neg2 b61) b5
  exact u8x8 (d12363 v h) b1 b475 b7 b540 b373 b476 (neg2 b378) (neg2 b84)

theorem d12679 (v : Nat → Prop) (h : Inputs v) : ¬ v 44 ∨ ¬ v 38 ∨ ¬ v 14 ∨ v 58 ∨ v 129 ∨ ¬ v 8 ∨ ¬ v 3 ∨ ¬ v 36 ∨ ¬ v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b129 : ¬ v 129 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b41 : ¬ v 41 := u4x2 h.g3.c255 (neg2 b3) (neg2 b8) (neg2 b44)
  have b47 : ¬ v 47 := u4x3 h.g3.c273 (neg2 b8) (neg2 b14) (neg2 b44)
  have b46 : ¬ v 46 := u4x3 h.g6.c524 (neg2 b36) (neg2 b38) (neg2 b44)
  have b128 : ¬ v 128 := u2x0 h.g8.c708 b47
  have b127 : ¬ v 127 := u2x0 h.g8.c705 b46
  exact u6x6 (d9800 v h) b58 (neg2 b76) b127 b128 b129 b41

theorem d12680 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ v 7 ∨ v 62 ∨ ¬ v 17 ∨ v 509 ∨ ¬ v 137 ∨ ¬ v 36 ∨ ¬ v 2 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b20 : ¬ v 20 := u6x0 (d12640 v h) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b98 : ¬ v 98 := u5x0 (d10323 v h) b7 b208 b207 b206
  have b129 : ¬ v 129 := u2x0 h.g8.c709 b98
  have b8 : v 8 := u11x0 (d12672 v h) (neg2 b17) b509 (neg2 b137) (neg2 b36) (neg2 b2) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b6 : ¬ v 6 := u12x0 (d12677 v h) b62 (neg2 b17) b509 (neg2 b137) (neg2 b36) (neg2 b2) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b508 : ¬ v 508 := u6x2 (d10511 v h) b476 b475 b208 b207 b206
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b410 : ¬ v 410 := u2x0 h.g24.c2145 b323
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b100 : ¬ v 100 := u5x0 (d10322 v h) b20 b208 b207 b206
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b72 : v 72 := u2x0 h.g8.c729 (neg2 b60)
  have b76 : v 76 := u2x0 h.g14.c1281 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b614 : ¬ v 614 := u9x3 (d12646 v h) b475 b477 b476 b509 (neg2 b29) b207 b208 b206
  have b458 : ¬ v 458 := u2x0 h.g27.c2354 (neg2 b341)
  have b542 : ¬ v 542 := u3x0 h.g31.c2698 (neg2 b341) b7
  have b578 : ¬ v 578 := u3x0 h.g35.c3077 (neg2 b341) b20
  have b343 : v 343 := u7x3 (d10086 v h) b7 (neg2 b84) b342 (neg2 b341) b345 b346
  have b58 : ¬ v 58 := u3x1 h.g20.c1813 (neg2 b343) b7
  have b79 : ¬ v 79 := u3x1 h.g20.c1815 (neg2 b343) b20
  have b183 : v 183 := u6x3 (d9836 v h) b79 (neg2 b72) b184 b182 b6
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b39 : ¬ v 39 := u4x3 h.g3.c245 (neg2 b8) (neg2 b14) (neg2 b36)
  have b123 : ¬ v 123 := u2x0 h.g8.c694 b39
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b44 : ¬ v 44 := u9x0 (d12679 v h) (neg2 b38) (neg2 b14) b58 b129 (neg2 b8) (neg2 b3) (neg2 b36) (neg2 b76)
  have b393 : ¬ v 393 := u2x0 h.g23.c2100 b44
  have b457 : ¬ v 457 := u2x0 h.g27.c2352 b44
  have b59 : v 59 := u5x0 (d9718 v h) (neg2 b378) b393 b394 b7
  have b61 : v 61 := u5x0 (d9932 v h) (neg2 b378) b20 b457 b458
  have b540 : ¬ v 540 := u3x0 h.g31.c2679 (neg2 b59) b1
  have b19 : v 19 := u20x1 (d12678 v h) (neg2 b61) b39 b578 b542 b614 b7 b410 b475 b575 b476 (neg2 b378) b33 b1 (neg2 b2) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b84)
  have b373 : v 373 := u8x4 (d12363 v h) b1 b475 b7 b540 b476 (neg2 b378) (neg2 b84)
  have b5 : ¬ v 5 := u4x1 h.g0.c36 (neg2 b2) (neg2 b18) (neg2 b19)
  exact u3x3 h.g23.c2050 (neg2 b373) (neg2 b61) b5

theorem d12681 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 62 ∨ ¬ v 17 ∨ v 509 ∨ ¬ v 137 ∨ ¬ v 36 ∨ ¬ v 2 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : v 8 := u11x0 (d12672 v h) (neg2 b17) b509 (neg2 b137) (neg2 b36) (neg2 b2) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b20 : ¬ v 20 := u6x0 (d12640 v h) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b6 : ¬ v 6 := u12x0 (d12677 v h) b62 (neg2 b17) b509 (neg2 b137) (neg2 b36) (neg2 b2) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b508 : ¬ v 508 := u6x2 (d10511 v h) b476 b475 b208 b207 b206
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b477 : v 477 := u13x0 (d12680 v h) b7 b62 (neg2 b17) b509 (neg2 b137) (neg2 b36) (neg2 b2) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b374 : ¬ v 374 := u3x0 h.g23.c2059 (neg2 b293) b7
  have b59 : v 59 := u5x0 (d9718 v h) (neg2 b378) b393 b394 b7
  have b373 : v 373 := u5x4 (d10305 v h) b7 (neg2 b378) b374 b375
  have b540 : ¬ v 540 := u3x0 h.g31.c2679 (neg2 b59) b1
  have b542 : v 542 := u6x2 (d10128 v h) b7 (neg2 b293) b540 b539 (neg2 b84)
  have b9 : v 9 := u3x2 h.g31.c2699 (neg2 b542) (neg2 b347)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b5 : ¬ v 5 := u5x3 (d6091 v h) (neg2 b9) (neg2 b8) (neg2 b2) (neg2 b3)
  have b444 : v 444 := u5x4 (d10345 v h) b21 (neg2 b347) b445 b443
  have b61 : ¬ v 61 := u3x1 h.g23.c2050 (neg2 b373) b5
  exact u2x2 h.g26.c2299 (neg2 b444) b61

theorem d12682 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ v 612 ∨ ¬ v 7 ∨ v 475 ∨ v 6 ∨ v 575 ∨ v 476 ∨ v 33 ∨ ¬ v 8 ∨ v 90 ∨ v 509 ∨ v 346 ∨ v 207 ∨ v 182 ∨ ¬ v 36 ∨ v 20 ∨ ¬ v 93 ∨ ¬ v 102 ∨ ¬ v 60 ∨ v 206 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b346 : ¬ v 346 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b182 : ¬ v 182 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b508 : ¬ v 508 := u6x2 (d10511 v h) b476 b475 b208 b207 b206
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b100 : ¬ v 100 := u5x0 (d10322 v h) b20 b208 b207 b206
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b72 : v 72 := u2x0 h.g8.c729 (neg2 b60)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b614 : ¬ v 614 := u9x3 (d12646 v h) b475 b477 b476 b509 (neg2 b29) b207 b208 b206
  have b578 : ¬ v 578 := u3x0 h.g35.c3077 (neg2 b341) b20
  have b343 : v 343 := u6x2 (d10084 v h) b90 b342 (neg2 b341) b345 b346
  have b275 : ¬ v 275 := u5x0 (d10274 v h) b33 b614 b612 (neg2 b102)
  have b83 : v 83 := u2x1 h.g20.c1811 (neg2 b343)
  have b79 : ¬ v 79 := u3x1 h.g20.c1815 (neg2 b343) b20
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b183 : v 183 := u6x3 (d9836 v h) b79 (neg2 b72) b184 b182 b6
  have b373 : v 373 := u4x3 (d10301 v h) (neg2 b83) b374 b375
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b13 : ¬ v 13 := u4x1 h.g0.c21 (neg2 b7) (neg2 b8) (neg2 b14)
  have b39 : ¬ v 39 := u4x3 h.g3.c245 (neg2 b8) (neg2 b14) (neg2 b36)
  have b65 : ¬ v 65 := u3x1 h.g23.c2054 (neg2 b373) b13
  have b311 : ¬ v 311 := u5x1 (d10277 v h) b39 b614 b612 (neg2 b102)
  have b576 : ¬ v 576 := u2x0 h.g35.c3056 b65
  exact u5x5 (d10199 v h) b311 b576 b578 b575 (neg2 b93)

theorem d12683 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ ¬ v 17 ∨ v 509 ∨ ¬ v 137 ∨ ¬ v 36 ∨ ¬ v 2 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : v 8 := u11x0 (d12672 v h) (neg2 b17) b509 (neg2 b137) (neg2 b36) (neg2 b2) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b90 : ¬ v 90 := u5x0 (d11611 v h) (neg2 b69) (neg2 b137) (neg2 b17) (neg2 b18)
  have b89 : ¬ v 89 := u5x0 (d11592 v h) (neg2 b137) (neg2 b69) (neg2 b18) (neg2 b17)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b20 : ¬ v 20 := u6x0 (d12640 v h) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b100 : ¬ v 100 := u5x0 (d10322 v h) b20 b208 b207 b206
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b72 : v 72 := u2x0 h.g8.c729 (neg2 b60)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b6 : ¬ v 6 := u12x0 (d12677 v h) b62 (neg2 b17) b509 (neg2 b137) (neg2 b36) (neg2 b2) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b508 : ¬ v 508 := u6x2 (d10511 v h) b476 b475 b208 b207 b206
  have b7 : v 7 := u12x0 (d12681 v h) b62 (neg2 b17) b509 (neg2 b137) (neg2 b36) (neg2 b2) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b477 : v 477 := u20x0 (d12682 v h) b612 (neg2 b7) b475 b6 b575 b476 b33 (neg2 b8) b90 b509 b346 b207 b182 (neg2 b36) b20 (neg2 b93) (neg2 b102) (neg2 b60) b206
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b295 : v 295 := u6x2 (d10028 v h) b89 b298 (neg2 b293) b297 b294
  have b79 : ¬ v 79 := u3x1 h.g16.c1443 (neg2 b295) b20
  have b183 : v 183 := u6x3 (d9836 v h) b79 (neg2 b72) b184 b182 b6
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b23 : ¬ v 23 := u4x3 h.g2.c174 (neg2 b3) (neg2 b14) (neg2 b17)
  have b13 : ¬ v 13 := u4x1 h.g0.c21 (neg2 b7) (neg2 b8) (neg2 b14)
  have b39 : ¬ v 39 := u4x3 h.g3.c245 (neg2 b8) (neg2 b14) (neg2 b36)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b359 : ¬ v 359 := u5x1 (d10125 v h) b39 b509 b508 b507
  have b5 : v 5 := u6x4 (d9832 v h) b79 (neg2 b57) b179 b177 b178
  have b578 : ¬ v 578 := u2x0 h.g35.c3073 b359
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b576 : v 576 := u6x2 (d10201 v h) (neg2 b293) b20 b578 b575 (neg2 b93)
  have b335 : ¬ v 335 := u5x1 (d10121 v h) b35 b509 b508 b507
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b444 : v 444 := u4x3 (d10342 v h) b335 b445 b443
  exact u3x3 h.g26.c2306 (neg2 b444) (neg2 b65) b23

theorem d12684 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 608 ∨ ¬ v 382 ∨ v 32 ∨ v 16 ∨ v 15 ∨ v 59 ∨ v 607 ∨ v 80 ∨ ¬ v 62 ∨ v 1 ∨ ¬ v 17 ∨ ¬ v 101 ∨ ¬ v 137 ∨ ¬ v 18 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inl z))
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b607 : ¬ v 607 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b543 : ¬ v 543 := u3x0 h.g31.c2717 (neg2 b382) b16
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b318 : ¬ v 318 := u2x0 h.g18.c1608 (neg2 b60)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b213 : v 213 := u6x3 (d9856 v h) b80 (neg2 b57) b7 b212 b214
  have b365 : ¬ v 365 := u7x0 (d12670 v h) b540 (neg2 b382) b15 b59 b1 (neg2 b84)
  have b94 : v 94 := u2x1 h.g12.c1064 (neg2 b213)
  have b610 : ¬ v 610 := u2x0 h.g38.c3411 b365
  have b321 : ¬ v 321 := u3x0 h.g18.c1640 (neg2 b94) b32
  have b317 : v 317 := u5x0 (d10263 v h) b610 b608 (neg2 b101) b607
  exact u11x11 (d12671 v h) (neg2 b317) b321 b543 b373 b16 b544 (neg2 b17) (neg2 b137) (neg2 b18) b318 (neg2 b69)

theorem d12685 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 62 ∨ ¬ v 8 ∨ ¬ v 17 ∨ v 509 ∨ ¬ v 137 ∨ ¬ v 36 ∨ ¬ v 2 ∨ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b89 : ¬ v 89 := u5x0 (d11592 v h) (neg2 b137) (neg2 b69) (neg2 b18) (neg2 b17)
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b293 : ¬ v 293 := u6x3 (d10028 v h) b89 b298 b295 b297 b294
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b90 : ¬ v 90 := u5x0 (d11611 v h) (neg2 b69) (neg2 b137) (neg2 b17) (neg2 b18)
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b341 : ¬ v 341 := u6x3 (d10084 v h) b90 b342 b343 b345 b346
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b87 : ¬ v 87 := u5x0 (d6976 v h) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b18)
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b475 : ¬ v 475 := u12x0 (d12651 v h) b444 b339 b291 b19 (neg2 b6) b207 (neg2 b3) b208 b20 (neg2 b60) b206
  have b476 : v 476 := u4x2 (d10359 v h) b341 b477 b475
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b21 : ¬ v 21 := u4x1 h.g3.c318 (neg2 b18) (neg2 b26) (neg2 b29)
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b25 : ¬ v 25 := u4x2 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b26)
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b607 : ¬ v 607 := u2x0 (d8418 v h) b25
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b32 : ¬ v 32 := u4x3 h.g3.c321 (neg2 b18) (neg2 b24) (neg2 b26)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b608 : ¬ v 608 := u2x0 h.g38.c3394 b66
  have b7 : v 7 := u17x0 (d12684 v h) b608 (neg2 b382) b32 b16 b15 b59 b607 b80 (neg2 b62) b1 (neg2 b17) (neg2 b101) (neg2 b137) (neg2 b18) (neg2 b60) (neg2 b69)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b5 : ¬ v 5 := u4x0 h.g0.c14 (neg2 b7) (neg2 b6) (neg2 b8)
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b172 : ¬ v 172 := u3x0 h.g10.c899 (neg2 b84) b5
  have b173 : v 173 := u3x2 (d10333 v h) b5 b172
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b375 : ¬ v 375 := u3x0 h.g23.c2068 (neg2 b347) b9
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b374 : v 374 := u5x2 (d10308 v h) b15 (neg2 b382) b375 b373
  have b81 : v 81 := u6x0 (d9880 v h) (neg2 b57) b248 b249 b9 b247
  have b575 : ¬ v 575 := u2x0 h.g34.c3046 (neg2 b81)
  have b443 : ¬ v 443 := u2x0 h.g26.c2289 (neg2 b81)
  exact u10x10 (d10566 v h) (neg2 b62) (neg2 b374) (neg2 b347) b20 (neg2 b93) b443 b575 b21 (neg2 b2) (neg2 b18)

theorem d12686 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 509 ∨ ¬ v 137 ∨ ¬ v 36 ∨ ¬ v 2 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inl z))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b20 : ¬ v 20 := u6x0 (d12640 v h) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b87 : ¬ v 87 := u5x0 (d6976 v h) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b18)
  have b89 : ¬ v 89 := u5x0 (d11592 v h) (neg2 b137) (neg2 b69) (neg2 b18) (neg2 b17)
  have b90 : ¬ v 90 := u5x0 (d11611 v h) (neg2 b69) (neg2 b137) (neg2 b17) (neg2 b18)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b8 : v 8 := u11x0 (d12672 v h) (neg2 b17) b509 (neg2 b137) (neg2 b36) (neg2 b2) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b62 : v 62 := u11x0 (d12683 v h) (neg2 b17) b509 (neg2 b137) (neg2 b36) (neg2 b2) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b293 : ¬ v 293 := u6x3 (d10028 v h) b89 b298 b295 b297 b294
  have b341 : ¬ v 341 := u6x3 (d10084 v h) b90 b342 b343 b345 b346
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b6 : ¬ v 6 := u13x0 (d12685 v h) (neg2 b62) (neg2 b8) (neg2 b17) b509 (neg2 b137) (neg2 b36) (neg2 b2) b20 (neg2 b93) (neg2 b18) (neg2 b60) (neg2 b69)
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b476 : v 476 := u4x2 (d10359 v h) b341 b477 b475
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b25 : ¬ v 25 := u4x2 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b26)
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b607 : ¬ v 607 := u2x0 (d8418 v h) b25
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b32 : ¬ v 32 := u4x3 h.g3.c321 (neg2 b18) (neg2 b24) (neg2 b26)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b608 : ¬ v 608 := u2x0 h.g38.c3394 b66
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b543 : ¬ v 543 := u3x0 h.g31.c2717 (neg2 b382) b16
  have b7 : v 7 := u17x0 (d12684 v h) b608 (neg2 b382) b32 b16 b15 b59 b607 b80 (neg2 b62) b1 (neg2 b17) (neg2 b101) (neg2 b137) (neg2 b18) (neg2 b60) (neg2 b69)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b375 : ¬ v 375 := u3x0 h.g23.c2068 (neg2 b347) b9
  have b542 : ¬ v 542 := u3x0 h.g31.c2699 (neg2 b347) b9
  have b410 : ¬ v 410 := u2x0 h.g24.c2145 b323
  have b374 : v 374 := u5x2 (d10308 v h) b15 (neg2 b382) b375 b373
  have b317 : ¬ v 317 := u7x0 (d11549 v h) b410 b15 b1 b542 (neg2 b84) b539
  have b413 : v 413 := u5x1 (d10501 v h) b414 (neg2 b374) (neg2 b69) (neg2 b137)
  have b614 : v 614 := u4x1 (d10271 v h) b317 b612 (neg2 b102)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b546 : ¬ v 546 := u6x1 (d11784 v h) (neg2 b614) (neg2 b347) b507 b508 b509
  exact u6x6 (d10140 v h) (neg2 b281) b4 b546 b544 b543 (neg2 b85)

theorem d12687 (v : Nat → Prop) (h : Inputs v) : ¬ v 373 ∨ v 11 ∨ v 542 ∨ ¬ v 341 ∨ v 539 ∨ v 17 ∨ v 20 ∨ ¬ v 93 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inl z))
  have b542 : ¬ v 542 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b578 : ¬ v 578 := u3x0 h.g35.c3077 (neg2 b341) b20
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b64 : ¬ v 64 := u3x1 h.g23.c2053 (neg2 b373) b11
  have b444 : ¬ v 444 := u3x0 h.g26.c2301 (neg2 b59) b17
  have b576 : ¬ v 576 := u3x0 h.g35.c3058 (neg2 b59) b17
  have b540 : ¬ v 540 := u2x0 h.g31.c2677 b64
  have b445 : v 445 := u5x2 (d10346 v h) (neg2 b341) b20 b443 b444
  have b19 : v 19 := u8x7 (d5982 v h) (neg2 b341) b20 (neg2 b93) b576 b444 b443 b575
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  exact u7x7 (d11388 v h) (neg2 b311) (neg2 b445) b539 b540 b542 (neg2 b84) (neg2 b19)

theorem d12688 (v : Nat → Prop) (h : Inputs v) : ¬ v 341 ∨ v 114 ∨ v 7 ∨ v 8 ∨ ¬ v 378 ∨ v 17 ∨ v 346 ∨ ¬ v 85 ∨ ¬ v 2 ∨ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 60 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b346 : ¬ v 346 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b539 : ¬ v 539 := u3x0 h.g30.c2673 (neg2 b378) b7
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b375 : ¬ v 375 := u3x0 h.g23.c2067 (neg2 b341) b7
  have b542 : ¬ v 542 := u3x0 h.g31.c2698 (neg2 b341) b7
  have b578 : ¬ v 578 := u3x0 h.g35.c3077 (neg2 b341) b20
  have b546 : ¬ v 546 := u3x0 h.g31.c2739 (neg2 b341) b8
  have b343 : v 343 := u7x3 (d10086 v h) b7 (neg2 b84) b342 (neg2 b341) b345 b346
  have b58 : ¬ v 58 := u3x1 h.g20.c1813 (neg2 b343) b7
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b11 : ¬ v 11 := u4x1 h.g0.c39 (neg2 b2) (neg2 b18) (neg2 b22)
  have b373 : ¬ v 373 := u9x0 (d12687 v h) b11 b542 (neg2 b341) b539 b17 b20 (neg2 b93) (neg2 b84)
  have b374 : v 374 := u5x2 (d10305 v h) b7 (neg2 b378) b375 b373
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b305 : ¬ v 305 := u3x1 h.g23.c2061 (neg2 b374) b11
  have b576 : v 576 := u5x2 (d10482 v h) (neg2 b275) b17 b578 (neg2 b93)
  have b540 : v 540 := u5x2 (d10127 v h) b305 b542 b539 (neg2 b84)
  have b544 : v 544 := u5x2 (d10135 v h) b305 b546 b543 (neg2 b85)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b4 : v 4 := u3x2 h.g31.c2721 (neg2 b544) (neg2 b60)
  have b14 : v 14 := u3x2 h.g31.c2725 (neg2 b544) (neg2 b65)
  have b13 : v 13 := u3x2 h.g31.c2684 (neg2 b540) (neg2 b65)
  exact u4x4 h.g0.c12 (neg2 b2) (neg2 b13) (neg2 b4) (neg2 b14)

theorem d12689 (v : Nat → Prop) (h : Inputs v) : ¬ v 373 ∨ v 11 ∨ v 445 ∨ ¬ v 293 ∨ v 539 ∨ v 7 ∨ ¬ v 347 ∨ v 17 ∨ ¬ v 2 ∨ ¬ v 18 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inl z))
  have b445 : ¬ v 445 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b64 : ¬ v 64 := u3x1 h.g23.c2053 (neg2 b373) b11
  have b444 : ¬ v 444 := u3x0 h.g26.c2301 (neg2 b59) b17
  have b540 : ¬ v 540 := u2x0 h.g31.c2677 b64
  have b21 : v 21 := u5x0 (d10345 v h) (neg2 b347) b445 b443 b444
  have b542 : v 542 := u6x2 (d10128 v h) b7 (neg2 b293) b540 b539 (neg2 b84)
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  exact u3x3 h.g31.c2699 (neg2 b542) (neg2 b347) b9

theorem d12690 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 8 ∨ ¬ v 347 ∨ v 476 ∨ ¬ v 378 ∨ v 17 ∨ ¬ v 137 ∨ ¬ v 2 ∨ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x0 (d10780 v h) b172 b17
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b98 : ¬ v 98 := u5x0 (d10323 v h) b7 b208 b207 b206
  have b539 : ¬ v 539 := u3x0 h.g30.c2673 (neg2 b378) b7
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b341 : ¬ v 341 := u14x0 (d12688 v h) b114 b7 b8 (neg2 b378) b17 b346 (neg2 b85) (neg2 b2) b20 (neg2 b93) (neg2 b18) (neg2 b60) (neg2 b84)
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b295 : v 295 := u7x3 (d10030 v h) b7 (neg2 b84) b298 (neg2 b293) b297 b294
  have b374 : ¬ v 374 := u3x0 h.g23.c2059 (neg2 b293) b7
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b82 : v 82 := u2x1 h.g16.c1439 (neg2 b295)
  have b58 : ¬ v 58 := u3x1 h.g16.c1441 (neg2 b295) b7
  have b380 : v 380 := u2x0 h.g30.c2659 (neg2 b82)
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b11 : ¬ v 11 := u4x1 h.g0.c39 (neg2 b2) (neg2 b18) (neg2 b22)
  have b373 : ¬ v 373 := u11x0 (d12689 v h) b11 b445 (neg2 b293) b539 b7 (neg2 b347) b17 (neg2 b2) (neg2 b18) (neg2 b84)
  have b375 : v 375 := u5x3 (d10305 v h) b7 (neg2 b378) b374 b373
  have b414 : v 414 := u7x0 (d11073 v h) b413 b11 (neg2 b137) b373 (neg2 b69) (neg2 b380)
  have b9 : v 9 := u3x2 h.g23.c2068 (neg2 b375) (neg2 b347)
  have b353 : ¬ v 353 := u3x1 h.g23.c2069 (neg2 b375) b11
  have b10 : v 10 := u3x2 h.g25.c2194 (neg2 b414) (neg2 b347)
  have b546 : ¬ v 546 := u2x0 h.g31.c2735 b353
  have b4 : ¬ v 4 := u4x2 h.g0.c10 (neg2 b2) (neg2 b9) (neg2 b10)
  have b544 : v 544 := u6x3 (d10136 v h) b8 (neg2 b293) b546 b543 (neg2 b85)
  exact u3x3 h.g31.c2721 (neg2 b544) (neg2 b60) b4

theorem d12691 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ v 612 ∨ v 34 ∨ v 8 ∨ v 476 ∨ v 17 ∨ v 509 ∨ v 346 ∨ ¬ v 29 ∨ v 207 ∨ ¬ v 137 ∨ v 20 ∨ ¬ v 93 ∨ ¬ v 102 ∨ v 342 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b346 : ¬ v 346 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x0 (d10780 v h) b172 b17
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b508 : ¬ v 508 := u6x2 (d10511 v h) b476 b475 b208 b207 b206
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b375 : ¬ v 375 := u4x0 (d12480 v h) (neg2 b137) (neg2 b69) b414
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b614 : ¬ v 614 := u9x3 (d12646 v h) b475 b477 b476 b509 (neg2 b29) b207 b208 b206
  have b578 : ¬ v 578 := u3x0 h.g35.c3077 (neg2 b341) b20
  have b343 : v 343 := u7x3 (d10088 v h) b8 (neg2 b85) b342 (neg2 b341) b345 b346
  have b281 : ¬ v 281 := u5x0 (d10278 v h) b34 b614 b612 (neg2 b102)
  have b83 : v 83 := u2x1 h.g20.c1811 (neg2 b343)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b374 : ¬ v 374 := u5x2 (d10501 v h) b414 b413 (neg2 b69) (neg2 b137)
  have b373 : v 373 := u4x3 (d10301 v h) (neg2 b83) b374 b375
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b444 : ¬ v 444 := u3x0 h.g26.c2301 (neg2 b59) b17
  have b576 : ¬ v 576 := u3x0 h.g35.c3058 (neg2 b59) b17
  have b445 : v 445 := u5x2 (d10346 v h) (neg2 b341) b20 b443 b444
  have b19 : v 19 := u8x7 (d5982 v h) (neg2 b341) b20 (neg2 b93) b576 b444 b443 b575
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b23 : v 23 := u3x2 h.g26.c2314 (neg2 b445) (neg2 b311)
  have b39 : v 39 := u5x0 (d10277 v h) (neg2 b311) b614 b612 (neg2 b102)
  have b35 : v 35 := u5x0 (d10273 v h) (neg2 b287) b614 b612 (neg2 b102)
  exact u4x4 h.g4.c353 (neg2 b19) (neg2 b23) (neg2 b35) (neg2 b39)

theorem d12692 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 62 ∨ v 509 ∨ ¬ v 137 ∨ ¬ v 36 ∨ ¬ v 2 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b20 : ¬ v 20 := u6x0 (d12640 v h) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b17 : ¬ v 17 := u10x0 (d12686 v h) b509 (neg2 b137) (neg2 b36) (neg2 b2) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x0 (d10780 v h) b172 b17
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b508 : ¬ v 508 := u6x2 (d10511 v h) b476 b475 b208 b207 b206
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b7 : v 7 := u13x0 (d12690 v h) b8 (neg2 b347) b476 (neg2 b378) b17 (neg2 b137) (neg2 b2) b20 (neg2 b93) (neg2 b18) (neg2 b60) (neg2 b69)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b375 : ¬ v 375 := u4x0 (d12480 v h) (neg2 b137) (neg2 b69) b414
  have b477 : v 477 := u16x0 (d12691 v h) b612 b34 b8 b476 b17 b509 b346 (neg2 b29) b207 (neg2 b137) b20 (neg2 b93) (neg2 b102) b342 (neg2 b69)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b295 : v 295 := u7x3 (d10032 v h) b8 (neg2 b85) b298 (neg2 b293) b297 b294
  have b374 : ¬ v 374 := u5x2 (d10501 v h) b414 b413 (neg2 b69) (neg2 b137)
  have b82 : v 82 := u2x1 h.g16.c1439 (neg2 b295)
  have b373 : v 373 := u4x3 (d10296 v h) (neg2 b82) b374 b375
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b444 : ¬ v 444 := u3x0 h.g26.c2301 (neg2 b59) b17
  have b576 : ¬ v 576 := u3x0 h.g35.c3058 (neg2 b59) b17
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b578 : v 578 := u6x3 (d10201 v h) (neg2 b293) b20 b576 b575 (neg2 b93)
  have b19 : v 19 := u8x7 (d5958 v h) (neg2 b293) b576 b20 (neg2 b93) b444 b443 b575
  have b35 : v 35 := u5x0 (d10121 v h) (neg2 b335) b509 b508 b507
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b39 : v 39 := u5x0 (d10125 v h) (neg2 b359) b509 b508 b507
  have b23 : v 23 := u5x0 (d10348 v h) (neg2 b359) b445 b443 b444
  exact u4x4 h.g4.c353 (neg2 b19) (neg2 b23) (neg2 b35) (neg2 b39)

theorem d12693 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ v 7 ∨ v 33 ∨ v 476 ∨ ¬ v 378 ∨ v 17 ∨ v 509 ∨ v 207 ∨ ¬ v 2 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b20 : ¬ v 20 := u6x0 (d12640 v h) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b98 : ¬ v 98 := u5x0 (d10323 v h) b7 b208 b207 b206
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b539 : ¬ v 539 := u3x0 h.g30.c2673 (neg2 b378) b7
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x0 (d10780 v h) b172 b17
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b508 : ¬ v 508 := u6x2 (d10511 v h) b476 b475 b208 b207 b206
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b614 : ¬ v 614 := u9x3 (d12646 v h) b475 b477 b476 b509 (neg2 b29) b207 b208 b206
  have b542 : ¬ v 542 := u3x0 h.g31.c2698 (neg2 b341) b7
  have b578 : ¬ v 578 := u3x0 h.g35.c3077 (neg2 b341) b20
  have b343 : v 343 := u7x3 (d10086 v h) b7 (neg2 b84) b342 (neg2 b341) b345 b346
  have b58 : ¬ v 58 := u3x1 h.g20.c1813 (neg2 b343) b7
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b11 : ¬ v 11 := u4x1 h.g0.c39 (neg2 b2) (neg2 b18) (neg2 b22)
  have b373 : ¬ v 373 := u9x0 (d12687 v h) b11 b542 (neg2 b341) b539 b17 b20 (neg2 b93) (neg2 b84)
  have b374 : v 374 := u5x2 (d10305 v h) b7 (neg2 b378) b375 b373
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b305 : ¬ v 305 := u3x1 h.g23.c2061 (neg2 b374) b11
  have b576 : v 576 := u5x2 (d10482 v h) (neg2 b275) b17 b578 (neg2 b93)
  have b612 : v 612 := u5x3 (d10274 v h) (neg2 b275) b33 b614 (neg2 b102)
  have b540 : v 540 := u5x2 (d10127 v h) b305 b542 b539 (neg2 b84)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b34 : v 34 := u3x2 h.g39.c3438 (neg2 b612) (neg2 b60)
  have b39 : v 39 := u3x2 h.g39.c3443 (neg2 b612) (neg2 b65)
  have b13 : v 13 := u3x2 h.g31.c2684 (neg2 b540) (neg2 b65)
  exact u4x4 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b34) (neg2 b39)

theorem d12694 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 33 ∨ v 476 ∨ ¬ v 378 ∨ v 17 ∨ v 509 ∨ v 207 ∨ ¬ v 2 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b20 : ¬ v 20 := u6x0 (d12640 v h) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x0 (d10780 v h) b172 b17
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b508 : ¬ v 508 := u6x2 (d10511 v h) b476 b475 b208 b207 b206
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b98 : ¬ v 98 := u5x0 (d10323 v h) b7 b208 b207 b206
  have b539 : ¬ v 539 := u3x0 h.g30.c2673 (neg2 b378) b7
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b477 : v 477 := u14x0 (d12693 v h) b7 b33 b476 (neg2 b378) b17 b509 b207 (neg2 b2) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b295 : v 295 := u7x3 (d10030 v h) b7 (neg2 b84) b298 (neg2 b293) b297 b294
  have b374 : ¬ v 374 := u3x0 h.g23.c2059 (neg2 b293) b7
  have b58 : ¬ v 58 := u3x1 h.g16.c1441 (neg2 b295) b7
  have b373 : v 373 := u5x4 (d10305 v h) b7 (neg2 b378) b374 b375
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b11 : v 11 := u11x1 (d12689 v h) (neg2 b373) b445 (neg2 b293) b539 b7 (neg2 b347) b17 (neg2 b2) (neg2 b18) (neg2 b84)
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  exact u4x4 h.g0.c39 (neg2 b2) (neg2 b11) (neg2 b18) (neg2 b22)

theorem d12695 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ v 614 ∨ ¬ v 341 ∨ v 612 ∨ v 17 ∨ v 20 ∨ ¬ v 93 ∨ ¬ v 102 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inl z))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b578 : ¬ v 578 := u3x0 h.g35.c3077 (neg2 b341) b20
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b444 : ¬ v 444 := u3x0 h.g26.c2301 (neg2 b59) b17
  have b576 : ¬ v 576 := u3x0 h.g35.c3058 (neg2 b59) b17
  have b445 : v 445 := u5x2 (d10346 v h) (neg2 b341) b20 b443 b444
  have b19 : v 19 := u8x7 (d5982 v h) (neg2 b341) b20 (neg2 b93) b576 b444 b443 b575
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b23 : v 23 := u3x2 h.g26.c2314 (neg2 b445) (neg2 b311)
  have b39 : v 39 := u5x0 (d10277 v h) (neg2 b311) b614 b612 (neg2 b102)
  have b35 : v 35 := u5x0 (d10273 v h) (neg2 b287) b614 b612 (neg2 b102)
  exact u4x4 h.g4.c353 (neg2 b19) (neg2 b23) (neg2 b35) (neg2 b39)

theorem d12696 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 79 ∨ ¬ v 7 ∨ ¬ v 8 ∨ v 192 ∨ v 179 ∨ ¬ v 36 ∨ v 194 ∨ ¬ v 60 ∨ v 177 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b177 : ¬ v 177 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b5 : ¬ v 5 := u4x0 h.g0.c14 (neg2 b7) (neg2 b6) (neg2 b8)
  have b193 : v 193 := u6x2 (d9844 v h) b79 (neg2 b75) b194 b35 b192
  have b178 : v 178 := u6x5 (d9832 v h) b79 (neg2 b57) b179 b177 b5
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  exact u4x4 h.g1.c105 (neg2 b7) (neg2 b13) (neg2 b36) (neg2 b39)

theorem d12697 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ ¬ v 7 ∨ ¬ v 8 ∨ v 192 ∨ v 184 ∨ v 179 ∨ v 182 ∨ ¬ v 36 ∨ v 194 ∨ ¬ v 60 ∨ v 177 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b184 : ¬ v 184 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b182 : ¬ v 182 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b177 : ¬ v 177 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b72 : v 72 := u2x0 h.g8.c729 (neg2 b60)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b6 : ¬ v 6 := u10x0 (d12696 v h) b79 (neg2 b7) (neg2 b8) b192 b179 (neg2 b36) b194 (neg2 b60) b177
  have b183 : v 183 := u6x3 (d9836 v h) b79 (neg2 b72) b184 b182 b6
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b13 : ¬ v 13 := u4x1 h.g0.c21 (neg2 b7) (neg2 b8) (neg2 b14)
  have b39 : ¬ v 39 := u4x3 h.g3.c245 (neg2 b8) (neg2 b14) (neg2 b36)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b193 : ¬ v 193 := u2x0 h.g11.c970 b39
  have b5 : v 5 := u6x4 (d9832 v h) b79 (neg2 b57) b179 b177 b178
  have b35 : v 35 := u6x4 (d9844 v h) b79 (neg2 b75) b193 b194 b192
  exact u4x4 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b35) (neg2 b36)

theorem d12698 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ ¬ v 59 ∨ v 612 ∨ v 476 ∨ v 475 ∨ v 17 ∨ v 509 ∨ ¬ v 29 ∨ v 207 ∨ v 20 ∨ ¬ v 93 ∨ ¬ v 102 ∨ v 206 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b614 : ¬ v 614 := u9x3 (d12646 v h) b475 b477 b476 b509 (neg2 b29) b207 b208 b206
  exact u8x8 (d12695 v h) (neg2 b59) b614 (neg2 b341) b612 b17 b20 (neg2 b93) (neg2 b102)

theorem d12699 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ v 509 ∨ ¬ v 137 ∨ ¬ v 36 ∨ ¬ v 2 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inl z))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b20 : ¬ v 20 := u6x0 (d12640 v h) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b17 : ¬ v 17 := u10x0 (d12686 v h) b509 (neg2 b137) (neg2 b36) (neg2 b2) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x0 (d10780 v h) b172 b17
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b100 : ¬ v 100 := u5x0 (d10322 v h) b20 b208 b207 b206
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b276 : ¬ v 276 := u2x0 h.g14.c1291 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b508 : ¬ v 508 := u6x2 (d10511 v h) b476 b475 b208 b207 b206
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b8 : v 8 := u11x0 (d12692 v h) b62 b509 (neg2 b137) (neg2 b36) (neg2 b2) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b402 : ¬ v 402 := u2x0 h.g24.c2123 b323
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b7 : v 7 := u13x0 (d12694 v h) b33 b476 (neg2 b378) b17 b509 b207 (neg2 b2) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b79 : v 79 := u11x0 (d12697 v h) (neg2 b7) (neg2 b8) b192 b184 b179 b182 (neg2 b36) b194 (neg2 b60) b177
  have b380 : v 380 := u2x0 h.g30.c2656 (neg2 b79)
  have b377 : v 377 := u2x0 h.g26.c2278 (neg2 b79)
  have b576 : ¬ v 576 := u2x0 h.g35.c3057 (neg2 b79)
  have b444 : ¬ v 444 := u2x0 h.g26.c2300 (neg2 b79)
  have b559 : ¬ v 559 := u2x0 h.g33.c2870 (neg2 b79)
  have b277 : ¬ v 277 := u3x0 h.g15.c1308 (neg2 b79) b17
  have b295 : ¬ v 295 := u3x0 h.g16.c1443 (neg2 b79) b20
  have b19 : v 19 := u9x8 (d5984 v h) b20 b475 (neg2 b93) b576 b444 b476 b443 b575
  have b275 : ¬ v 275 := u8x0 (d12104 v h) (neg2 b2) (neg2 b137) b279 (neg2 b69) b280 b276 b277
  have b5 : ¬ v 5 := u4x1 h.g0.c36 (neg2 b2) (neg2 b18) (neg2 b19)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b401 : ¬ v 401 := u2x0 h.g24.c2120 b275
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b59 : v 59 := u5x0 (d9716 v h) (neg2 b377) b390 b5 b389
  have b58 : ¬ v 58 := u3x0 (d9261 v h) b375 b374
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b11 : ¬ v 11 := u4x1 h.g1.c104 (neg2 b7) (neg2 b36) (neg2 b38)
  have b64 : ¬ v 64 := u5x0 (d9723 v h) (neg2 b380) b11 b401 b402
  have b560 : ¬ v 560 := u2x0 h.g33.c2882 b64
  have b477 : v 477 := u13x0 (d12698 v h) (neg2 b59) b612 b476 b475 b17 b509 (neg2 b29) b207 b20 (neg2 b93) (neg2 b102) b206
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b89 : v 89 := u6x0 (d10028 v h) b298 b295 (neg2 b293) b297 b294
  have b21 : v 21 := u5x0 (d10345 v h) (neg2 b347) b445 b443 b444
  have b42 : v 42 := u3x2 h.g8.c765 (neg2 b137) (neg2 b89)
  have b45 : v 45 := u5x0 (d10169 v h) (neg2 b347) (neg2 b89) b559 b560
  exact u4x4 h.g4.c374 (neg2 b18) (neg2 b21) (neg2 b42) (neg2 b45)

theorem d12700 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ v 1 ∨ v 540 ∨ v 576 ∨ v 444 ∨ v 17 ∨ ¬ v 2 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inl z))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b445 : ¬ v 445 := u3x0 h.g26.c2309 (neg2 b275) b17
  have b19 : v 19 := u6x4 (d12004 v h) (neg2 b275) b576 b444 b17 (neg2 b93)
  have b542 : v 542 := u5x1 (d8416 v h) (neg2 b275) b1 b540 (neg2 b84)
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b5 : ¬ v 5 := u4x1 h.g0.c36 (neg2 b2) (neg2 b18) (neg2 b19)
  exact u3x3 h.g31.c2697 (neg2 b542) (neg2 b335) b5

theorem d12701 (v : Nat → Prop) (h : Inputs v) : v 1 ∨ ¬ v 378 ∨ v 373 ∨ v 540 ∨ v 7 ∨ v 576 ∨ v 444 ∨ v 17 ∨ ¬ v 2 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : ¬ v 1 := fun z => rejected (Or.inl z)
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b275 : ¬ v 275 := u10x0 (d12700 v h) b1 b540 b576 b444 b17 (neg2 b2) (neg2 b93) (neg2 b18) (neg2 b84)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : v 375 := u5x3 (d10305 v h) b7 (neg2 b378) b374 b373
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b5 : v 5 := u7x3 (d12609 v h) (neg2 b323) b444 b1 b17 b540 (neg2 b84)
  have b19 : v 19 := u7x5 (d12003 v h) (neg2 b323) b576 b444 b17 b575 (neg2 b93)
  exact u4x4 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18) (neg2 b19)

theorem d12702 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ ¬ v 26 ∨ v 80 ∨ v 373 ∨ v 540 ∨ v 7 ∨ v 576 ∨ v 444 ∨ v 17 ∨ ¬ v 2 ∨ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x0 (d10780 v h) b172 b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b1 : v 1 := u12x0 (d12701 v h) (neg2 b378) b373 b540 b7 b576 b444 b17 (neg2 b2) (neg2 b93) (neg2 b18) (neg2 b84)
  have b25 : ¬ v 25 := u4x2 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b26)
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b213 : v 213 := u6x3 (d9856 v h) b80 (neg2 b57) b7 b212 b214
  have b94 : v 94 := u2x1 h.g12.c1064 (neg2 b213)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b19 : ¬ v 19 := u4x1 h.g3.c316 (neg2 b18) (neg2 b26) (neg2 b27)
  have b275 : ¬ v 275 := u6x0 (d12004 v h) b576 b444 b17 b19 (neg2 b93)
  have b323 : ¬ v 323 := u7x0 (d12003 v h) b576 b444 b17 b575 b19 (neg2 b93)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  exact u5x5 (d10305 v h) b7 (neg2 b378) b374 b375 b373

theorem d12703 (v : Nat → Prop) (h : Inputs v) : v 1 ∨ ¬ v 380 ∨ v 11 ∨ v 373 ∨ v 540 ∨ v 576 ∨ v 444 ∨ v 17 ∨ ¬ v 2 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : ¬ v 1 := fun z => rejected (Or.inl z)
  have b380 : v 380 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b275 : ¬ v 275 := u10x0 (d12700 v h) b1 b540 b576 b444 b17 (neg2 b2) (neg2 b93) (neg2 b18) (neg2 b84)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : v 375 := u5x3 (d10303 v h) b11 (neg2 b380) b374 b373
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b5 : v 5 := u7x3 (d12609 v h) (neg2 b323) b444 b1 b17 b540 (neg2 b84)
  have b19 : v 19 := u7x5 (d12003 v h) (neg2 b323) b576 b444 b17 b575 (neg2 b93)
  exact u4x4 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18) (neg2 b19)

theorem d12704 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 62 ∨ v 17 ∨ ¬ v 137 ∨ ¬ v 2 ∨ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x0 (d10780 v h) b172 b17
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b324 : ¬ v 324 := u2x0 h.g18.c1663 (neg2 b60)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b276 : ¬ v 276 := u2x0 h.g14.c1291 (neg2 b60)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b98 : ¬ v 98 := u5x0 (d10323 v h) b7 b208 b207 b206
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b293 : ¬ v 293 := u7x4 (d10030 v h) b7 (neg2 b84) b298 b295 b297 b294
  have b341 : ¬ v 341 := u7x4 (d10086 v h) b7 (neg2 b84) b342 b343 b345 b346
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b497 : ¬ v 497 := u2x0 h.g28.c2498 b293
  have b498 : ¬ v 498 := u2x0 h.g28.c2501 b341
  have b476 : v 476 := u4x2 (d10359 v h) b341 b477 b475
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b378 : ¬ v 378 := u15x0 (d12702 v h) (neg2 b26) b80 b373 b540 b7 b576 b444 b17 (neg2 b2) b20 (neg2 b93) (neg2 b18) (neg2 b60) (neg2 b69)
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b277 : ¬ v 277 := u2x0 h.g15.c1304 b82
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b325 : ¬ v 325 := u2x0 h.g19.c1676 b83
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b11 : ¬ v 11 := u4x1 h.g0.c39 (neg2 b2) (neg2 b18) (neg2 b22)
  have b30 : ¬ v 30 := u4x3 h.g3.c319 (neg2 b18) (neg2 b22) (neg2 b26)
  have b64 : ¬ v 64 := u5x0 (d9967 v h) b378 b30 b497 b498
  have b380 : v 380 := u2x0 h.g30.c2653 b64
  have b1 : v 1 := u12x0 (d12703 v h) (neg2 b380) b11 b373 b540 b576 b444 b17 (neg2 b2) (neg2 b93) (neg2 b18) (neg2 b84)
  have b25 : ¬ v 25 := u4x2 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b26)
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b328 : ¬ v 328 := u3x0 h.g19.c1702 (neg2 b101) b25
  have b280 : ¬ v 280 := u3x0 h.g15.c1330 (neg2 b101) b25
  have b323 : ¬ v 323 := u7x0 (d12103 v h) (neg2 b137) b327 (neg2 b69) b328 b324 b325
  have b275 : ¬ v 275 := u8x0 (d12104 v h) (neg2 b2) (neg2 b137) b279 (neg2 b69) b280 b276 b277
  have b402 : ¬ v 402 := u2x0 h.g24.c2123 b323
  have b401 : ¬ v 401 := u2x0 h.g24.c2120 b275
  exact u5x5 (d9722 v h) b59 (neg2 b380) b11 b401 b402

theorem d12705 (v : Nat → Prop) (h : Inputs v) : ¬ v 293 ∨ ¬ v 19 ∨ v 508 ∨ v 576 ∨ v 444 ∨ v 507 ∨ v 443 ∨ v 575 ∨ v 509 ∨ v 20 ∨ ¬ v 93 := by
  apply Classical.byContradiction
  intro rejected
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b578 : v 578 := u6x3 (d10201 v h) (neg2 b293) b20 b576 b575 (neg2 b93)
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b35 : v 35 := u5x0 (d10121 v h) (neg2 b335) b509 b508 b507
  have b39 : v 39 := u5x0 (d10125 v h) (neg2 b359) b509 b508 b507
  have b23 : v 23 := u5x0 (d10348 v h) (neg2 b359) b445 b443 b444
  exact u4x4 h.g4.c353 (neg2 b19) (neg2 b23) (neg2 b35) (neg2 b39)

theorem d12706 (v : Nat → Prop) (h : Inputs v) : v 476 ∨ v 34 ∨ ¬ v 7 ∨ ¬ v 62 ∨ v 17 ∨ v 509 ∨ ¬ v 137 ∨ ¬ v 36 ∨ v 20 ∨ ¬ v 93 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b476 : ¬ v 476 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x0 (d10780 v h) b172 b17
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b375 : ¬ v 375 := u4x0 (d12480 v h) (neg2 b137) (neg2 b69) b414
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b100 : ¬ v 100 := u5x0 (d10322 v h) b20 b208 b207 b206
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b19 : v 19 := u8x5 (d9531 v h) b20 (neg2 b93) b575 b476 b475 (neg2 b62) b443
  have b293 : ¬ v 293 := u11x0 (d12705 v h) (neg2 b19) b508 b576 b444 b507 b443 b575 b509 b20 (neg2 b93)
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b8 : v 8 := u16x3 (d12691 v h) b477 b612 b34 b476 b17 b509 b346 (neg2 b29) b207 (neg2 b137) b20 (neg2 b93) (neg2 b102) b342 (neg2 b69)
  have b59 : ¬ v 59 := u13x1 (d12698 v h) b477 b612 b476 b475 b17 b509 (neg2 b29) b207 b20 (neg2 b93) (neg2 b102) b206
  have b578 : ¬ v 578 := u3x0 h.g35.c3077 (neg2 b341) b20
  have b79 : v 79 := u11x0 (d12697 v h) (neg2 b7) (neg2 b8) b192 b184 b179 b182 (neg2 b36) b194 (neg2 b60) b177
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b275 : ¬ v 275 := u5x0 (d10482 v h) b17 b576 b578 (neg2 b93)
  have b374 : v 374 := u4x1 (d10299 v h) (neg2 b79) b375 b373
  exact u2x2 h.g23.c2056 (neg2 b374) b275

theorem d12707 (v : Nat → Prop) (h : Inputs v) : v 509 ∨ ¬ v 137 ∨ ¬ v 36 ∨ ¬ v 2 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : ¬ v 509 := fun z => rejected (Or.inl z)
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b20 : ¬ v 20 := u6x0 (d12640 v h) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b17 : ¬ v 17 := u10x0 (d12686 v h) b509 (neg2 b137) (neg2 b36) (neg2 b2) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x0 (d10780 v h) b172 b17
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b62 : v 62 := u10x0 (d12699 v h) b509 (neg2 b137) (neg2 b36) (neg2 b2) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b7 : v 7 := u10x0 (d12704 v h) (neg2 b62) b17 (neg2 b137) (neg2 b2) b20 (neg2 b93) (neg2 b18) (neg2 b60) (neg2 b69)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b375 : ¬ v 375 := u4x0 (d12480 v h) (neg2 b137) (neg2 b69) b414
  have b476 : v 476 := u13x0 (d12706 v h) b34 (neg2 b7) (neg2 b62) b17 b509 (neg2 b137) (neg2 b36) b20 (neg2 b93) (neg2 b102) (neg2 b60) (neg2 b69)
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b21 : ¬ v 21 := u4x1 h.g3.c318 (neg2 b18) (neg2 b26) (neg2 b29)
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b374 : ¬ v 374 := u10x1 (d10566 v h) (neg2 b62) (neg2 b347) b20 (neg2 b93) b443 b575 b21 (neg2 b2) (neg2 b18)
  have b578 : ¬ v 578 := u3x0 h.g35.c3078 (neg2 b347) b21
  have b445 : v 445 := u5x2 (d10345 v h) b21 (neg2 b347) b443 b444
  have b98 : ¬ v 98 := u5x0 (d10004 v h) b9 b243 b242 b241
  have b542 : ¬ v 542 := u3x0 h.g31.c2699 (neg2 b347) b9
  have b58 : ¬ v 58 := u3x0 (d9261 v h) b375 b374
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b23 : v 23 := u3x2 h.g26.c2314 (neg2 b445) (neg2 b311)
  have b19 : v 19 := u6x0 (d10203 v h) (neg2 b287) b576 b578 b575 (neg2 b93)
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b13 : ¬ v 13 := u4x1 h.g0.c40 (neg2 b2) (neg2 b18) (neg2 b23)
  have b5 : ¬ v 5 := u4x1 h.g0.c36 (neg2 b2) (neg2 b18) (neg2 b19)
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b539 : ¬ v 539 := u2x1 (d11127 v h) b13
  have b540 : v 540 := u6x3 (d10129 v h) b5 (neg2 b287) b542 b539 (neg2 b84)
  have b30 : ¬ v 30 := u4x3 h.g3.c319 (neg2 b18) (neg2 b22) (neg2 b26)
  have b64 : v 64 := u2x1 h.g31.c2677 (neg2 b540)
  exact u3x3 h.g28.c2431 (neg2 b476) (neg2 b64) b30

theorem d12708 (v : Nat → Prop) (h : Inputs v) : v 173 ∨ v 7 ∨ v 62 ∨ ¬ v 17 ∨ ¬ v 137 ∨ ¬ v 2 ∨ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : ¬ v 173 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b19 : v 19 := u13x3 (d12654 v h) b173 b62 b7 (neg2 b6) b1 (neg2 b137) (neg2 b2) b20 (neg2 b93) (neg2 b18) (neg2 b60) (neg2 b69)
  exact u4x4 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17) (neg2 b19)

theorem d12709 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 13 ∨ ¬ v 359 ∨ ¬ v 5 ∨ v 543 ∨ ¬ v 293 ∨ v 475 ∨ v 62 ∨ v 544 ∨ v 4 ∨ ¬ v 85 ∨ v 20 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b359 : v 359 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b6 : v 6 := u8x2 (d12669 v h) b62 b475 b8 b544 b4 (neg2 b85) b20
  have b546 : v 546 := u6x2 (d10136 v h) b8 (neg2 b293) b544 b543 (neg2 b85)
  have b14 : ¬ v 14 := u4x3 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6)
  exact u3x3 h.g31.c2741 (neg2 b546) (neg2 b359) b14

theorem d12710 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ v 19 ∨ ¬ v 542 ∨ ¬ v 373 ∨ v 543 ∨ ¬ v 376 ∨ v 58 ∨ ¬ v 293 ∨ v 475 ∨ v 7 ∨ v 62 ∨ ¬ v 17 ∨ ¬ v 3 ∨ ¬ v 85 ∨ ¬ v 36 ∨ ¬ v 2 ∨ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ v 124 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b542 : v 542 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b353 : v 353 := u2x1 h.g31.c2694 (neg2 b542)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b568 : ¬ v 568 := u3x0 h.g34.c2976 (neg2 b59) b1
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b567 : ¬ v 567 := u2x0 (d8415 v h) b1
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b5 : v 5 := u3x2 h.g23.c2050 (neg2 b373) (neg2 b61)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b578 : v 578 := u6x3 (d10201 v h) (neg2 b293) b20 b576 b575 (neg2 b93)
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b22 : v 22 := u3x2 h.g35.c3079 (neg2 b578) (neg2 b353)
  have b13 : v 13 := u3x2 h.g31.c2700 (neg2 b542) (neg2 b359)
  have b11 : ¬ v 11 := u4x1 h.g0.c39 (neg2 b2) (neg2 b18) (neg2 b22)
  have b570 : ¬ v 570 := u3x0 h.g34.c2997 (neg2 b353) b11
  have b91 : ¬ v 91 := u6x5 (d10185 v h) b7 (neg2 b293) b570 b567 b568
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b8 : v 8 := u12x0 (d12709 v h) (neg2 b13) (neg2 b359) (neg2 b5) b543 (neg2 b293) b475 b62 b544 b4 (neg2 b85) b20
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b9 : ¬ v 9 := u5x0 (d6091 v h) (neg2 b8) (neg2 b2) (neg2 b5) (neg2 b3)
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b347 : ¬ v 347 := u3x1 h.g31.c2699 (neg2 b542) b9
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b514 : ¬ v 514 := u2x0 h.g29.c2583 b347
  have b518 : ¬ v 518 := u2x0 h.g30.c2594 b347
  have b34 : ¬ v 34 := u4x2 h.g4.c347 (neg2 b18) (neg2 b22) (neg2 b38)
  have b513 : v 513 := u4x1 (d9771 v h) (neg2 b59) b514 b33
  have b517 : v 517 := u5x3 (d9977 v h) (neg2 b60) (neg2 b376) b34 b518
  have b41 : v 41 := u2x1 h.g29.c2582 (neg2 b513)
  have b42 : v 42 := u2x1 h.g29.c2593 (neg2 b517)
  exact u4x4 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b41) (neg2 b42)

theorem d12711 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 414 ∨ ¬ v 5 ∨ ¬ v 65 ∨ ¬ v 373 ∨ v 411 ∨ ¬ v 293 ∨ v 475 ∨ v 62 ∨ v 544 ∨ v 4 ∨ ¬ v 85 ∨ v 20 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b6 : v 6 := u8x2 (d12669 v h) b62 b475 b8 b544 b4 (neg2 b85) b20
  exact u7x7 (d12658 v h) (neg2 b65) (neg2 b5) (neg2 b373) b413 b414 b411 (neg2 b6)

theorem d12712 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 542 ∨ ¬ v 373 ∨ v 543 ∨ v 411 ∨ ¬ v 376 ∨ v 58 ∨ ¬ v 293 ∨ v 475 ∨ v 134 ∨ v 7 ∨ v 62 ∨ ¬ v 17 ∨ ¬ v 3 ∨ ¬ v 85 ∨ ¬ v 36 ∨ ¬ v 2 ∨ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ v 124 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b542 : v 542 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b134 : ¬ v 134 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))
  have b353 : v 353 := u2x1 h.g31.c2694 (neg2 b542)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b568 : ¬ v 568 := u3x0 h.g34.c2976 (neg2 b59) b1
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b457 : ¬ v 457 := u2x0 h.g27.c2351 (neg2 b293)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b567 : ¬ v 567 := u2x0 (d8415 v h) b1
  have b77 : v 77 := u2x0 h.g18.c1653 (neg2 b60)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b61 : ¬ v 61 := u21x0 (d12710 v h) b19 (neg2 b542) (neg2 b373) b543 (neg2 b376) b58 (neg2 b293) b475 b7 b62 (neg2 b17) (neg2 b3) (neg2 b85) (neg2 b36) (neg2 b2) b20 (neg2 b93) (neg2 b18) b124 (neg2 b60)
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b458 : v 458 := u5x4 (d9932 v h) b61 (neg2 b378) b20 b457
  have b576 : v 576 := u8x4 (d6887 v h) (neg2 b378) (neg2 b93) b475 b444 b476 b19 b20
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b22 : v 22 := u5x0 (d10347 v h) (neg2 b353) b445 b443 b444
  have b52 : v 52 := u2x1 h.g27.c2355 (neg2 b458)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b5 : v 5 := u3x2 h.g31.c2697 (neg2 b542) (neg2 b335)
  have b11 : ¬ v 11 := u4x1 h.g0.c39 (neg2 b2) (neg2 b18) (neg2 b22)
  have b12 : ¬ v 12 := u4x1 h.g2.c173 (neg2 b3) (neg2 b17) (neg2 b22)
  have b570 : ¬ v 570 := u3x0 h.g34.c2997 (neg2 b353) b11
  have b414 : ¬ v 414 := u3x0 h.g25.c2195 (neg2 b353) b12
  have b91 : ¬ v 91 := u6x5 (d10185 v h) b7 (neg2 b293) b570 b567 b568
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b133 : ¬ v 133 := u2x0 h.g8.c720 b91
  have b8 : v 8 := u13x0 (d12711 v h) b414 (neg2 b5) (neg2 b65) (neg2 b373) b411 (neg2 b293) b475 b62 b544 b4 (neg2 b85) b20
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b49 : ¬ v 49 := u4x2 h.g3.c283 (neg2 b3) (neg2 b8) (neg2 b52)
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b132 : v 132 := u6x2 (d9804 v h) b58 (neg2 b77) b133 b49 b134
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b54 : v 54 := u2x1 h.g8.c719 (neg2 b132)
  exact u4x4 h.g6.c552 (neg2 b36) (neg2 b38) (neg2 b52) (neg2 b54)

theorem d12713 (v : Nat → Prop) (h : Inputs v) : ¬ v 373 ∨ v 543 ∨ v 411 ∨ ¬ v 376 ∨ v 58 ∨ ¬ v 293 ∨ v 475 ∨ v 134 ∨ v 7 ∨ v 62 ∨ ¬ v 17 ∨ ¬ v 3 ∨ ¬ v 85 ∨ ¬ v 36 ∨ ¬ v 2 ∨ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ v 124 ∨ ¬ v 60 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inl z))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b134 : ¬ v 134 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b457 : ¬ v 457 := u2x0 h.g27.c2351 (neg2 b293)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b540 : ¬ v 540 := u3x0 h.g31.c2679 (neg2 b59) b1
  have b542 : v 542 := u6x2 (d10128 v h) b7 (neg2 b293) b540 b539 (neg2 b84)
  have b19 : v 19 := u22x0 (d12712 v h) (neg2 b542) (neg2 b373) b543 b411 (neg2 b376) b58 (neg2 b293) b475 b134 b7 b62 (neg2 b17) (neg2 b3) (neg2 b85) (neg2 b36) (neg2 b2) b20 (neg2 b93) (neg2 b18) b124 (neg2 b60)
  have b5 : ¬ v 5 := u4x1 h.g0.c36 (neg2 b2) (neg2 b18) (neg2 b19)
  have b61 : ¬ v 61 := u3x1 h.g23.c2050 (neg2 b373) b5
  have b335 : ¬ v 335 := u3x1 h.g31.c2697 (neg2 b542) b5
  have b458 : v 458 := u5x4 (d9932 v h) b61 (neg2 b378) b20 b457
  exact u2x2 h.g27.c2353 (neg2 b458) b335

theorem d12714 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 62 ∨ ¬ v 17 ∨ ¬ v 509 ∨ ¬ v 137 ∨ ¬ v 36 ∨ ¬ v 2 ∨ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ v 124 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b98 : ¬ v 98 := u5x0 (d10323 v h) b7 b208 b207 b206
  have b134 : ¬ v 134 := u2x0 h.g8.c723 b98
  have b173 : v 173 := u11x0 (d12708 v h) b7 b62 (neg2 b17) (neg2 b137) (neg2 b2) b20 (neg2 b93) (neg2 b18) (neg2 b60) (neg2 b69)
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b477 : v 477 := u7x0 (d10375 v h) b476 b475 (neg2 b509) b208 b207 b206
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b295 : v 295 := u7x3 (d10030 v h) b7 (neg2 b84) b298 (neg2 b293) b297 b294
  have b374 : ¬ v 374 := u3x0 h.g23.c2059 (neg2 b293) b7
  have b82 : v 82 := u2x1 h.g16.c1439 (neg2 b295)
  have b58 : ¬ v 58 := u3x1 h.g16.c1441 (neg2 b295) b7
  have b380 : v 380 := u2x0 h.g30.c2659 (neg2 b82)
  have b376 : v 376 := u2x0 h.g24.c2155 (neg2 b82)
  have b411 : ¬ v 411 := u2x0 h.g24.c2164 (neg2 b82)
  have b543 : ¬ v 543 := u2x0 h.g31.c2709 (neg2 b82)
  have b373 : ¬ v 373 := u21x0 (d12713 v h) b543 b411 (neg2 b376) b58 (neg2 b293) b475 b134 b7 b62 (neg2 b17) (neg2 b3) (neg2 b85) (neg2 b36) (neg2 b2) b20 (neg2 b93) (neg2 b18) b124 (neg2 b60) (neg2 b84)
  have b540 : v 540 := u8x3 (d12363 v h) b1 b475 b7 b373 b476 (neg2 b378) (neg2 b84)
  have b375 : v 375 := u4x2 (d10296 v h) (neg2 b82) b374 b373
  have b64 : v 64 := u2x1 h.g31.c2677 (neg2 b540)
  have b59 : ¬ v 59 := u3x1 h.g31.c2679 (neg2 b540) b1
  have b414 : v 414 := u4x3 (d12480 v h) (neg2 b375) (neg2 b137) (neg2 b69)
  have b394 : v 394 := u5x3 (d9718 v h) b59 (neg2 b378) b393 b7
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b52 : v 52 := u2x1 h.g23.c2103 (neg2 b394)
  have b546 : ¬ v 546 := u3x0 h.g31.c2737 (neg2 b329) b4
  have b8 : v 8 := u6x0 (d10136 v h) (neg2 b293) b546 b544 b543 (neg2 b85)
  have b305 : v 305 := u5x0 (d10135 v h) b546 b544 b543 (neg2 b85)
  have b433 : ¬ v 433 := u2x0 h.g25.c2247 (neg2 b305)
  have b38 : v 38 := u3x2 h.g29.c2565 (neg2 b509) (neg2 b305)
  have b12 : ¬ v 12 := u4x1 h.g3.c244 (neg2 b8) (neg2 b36) (neg2 b38)
  have b54 : ¬ v 54 := u4x3 h.g6.c552 (neg2 b36) (neg2 b38) (neg2 b52)
  have b434 : v 434 := u5x3 (d9917 v h) (neg2 b64) (neg2 b380) b12 b433
  exact u2x2 h.g25.c2251 (neg2 b434) b54

theorem d12715 (v : Nat → Prop) (h : Inputs v) : ¬ v 304 ∨ v 207 ∨ ¬ v 36 ∨ v 208 ∨ ¬ v 102 ∨ v 242 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b304 : v 304 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b103 : v 103 := u2x1 h.g17.c1506 (neg2 b304)
  have b37 : v 37 := u3x2 h.g17.c1511 (neg2 b304) (neg2 b102)
  exact u7x7 (d12386 v h) (neg2 b103) (neg2 b37) b208 b207 (neg2 b36) b242 (neg2 b69)

theorem d12716 (v : Nat → Prop) (h : Inputs v) : ¬ v 475 ∨ ¬ v 17 ∨ v 304 ∨ ¬ v 299 ∨ ¬ v 29 ∨ ¬ v 3 ∨ ¬ v 85 ∨ ¬ v 93 ∨ v 300 := by
  apply Classical.byContradiction
  intro rejected
  have b475 : v 475 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b304 : ¬ v 304 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b300 : ¬ v 300 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b25 : v 25 := u2x0 (d8420 v h) (neg2 b475)
  have b82 : ¬ v 82 := u2x1 h.g27.c2416 (neg2 b475)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b25) (neg2 b29)
  have b21 : ¬ v 21 := u4x1 h.g3.c312 (neg2 b17) (neg2 b25) (neg2 b29)
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b303 : v 303 := u7x5 (d10037 v h) b10 (neg2 b85) (neg2 b299) b301 b300 b304
  exact u3x3 h.g17.c1502 (neg2 b303) (neg2 b93) b21

theorem d12717 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 359 ∨ v 35 ∨ v 548 ∨ ¬ v 5 ∨ ¬ v 444 ∨ ¬ v 59 ∨ v 543 ∨ v 411 ∨ v 79 ∨ ¬ v 477 ∨ v 413 ∨ v 62 ∨ v 475 ∨ v 4 ∨ v 1 ∨ ¬ v 17 ∨ ¬ v 509 ∨ ¬ v 29 ∨ v 189 ∨ ¬ v 3 ∨ ¬ v 85 ∨ v 20 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b359 : v 359 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))))
  have b540 : ¬ v 540 := u3x0 h.g31.c2679 (neg2 b59) b1
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b547 : ¬ v 547 := u3x0 h.g31.c2755 (neg2 b378) b20
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b546 : v 546 := u6x2 (d10136 v h) b8 (neg2 b293) b544 b543 (neg2 b85)
  have b13 : ¬ v 13 := u12x1 (d12709 v h) b8 (neg2 b359) (neg2 b5) b543 (neg2 b293) b475 b62 b544 b4 (neg2 b85) b20
  have b550 : ¬ v 550 := u11x3 (d11713 v h) (neg2 b546) (neg2 b29) (neg2 b102) b413 (neg2 b444) b411 (neg2 b509) b4 (neg2 b3) (neg2 b17)
  have b542 : ¬ v 542 := u3x0 h.g31.c2700 (neg2 b359) b13
  have b86 : ¬ v 86 := u6x2 (d10146 v h) (neg2 b293) b20 b548 b547 b550
  have b9 : v 9 := u6x0 (d10133 v h) (neg2 b299) b542 b540 b539 (neg2 b84)
  have b305 : v 305 := u5x2 (d11868 v h) b1 b542 (neg2 b84) (neg2 b59)
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b38 : v 38 := u3x2 h.g29.c2565 (neg2 b509) (neg2 b305)
  have b30 : v 30 := u3x2 h.g28.c2439 (neg2 b477) (neg2 b305)
  have b188 : v 188 := u6x3 (d9841 v h) b79 (neg2 b74) b189 b187 b27
  have b193 : v 193 := u6x2 (d9844 v h) b79 (neg2 b75) b194 b35 b192
  have b31 : v 31 := u2x1 h.g11.c956 (neg2 b188)
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  exact u4x4 h.g5.c446 (neg2 b30) (neg2 b31) (neg2 b38) (neg2 b39)

theorem d12718 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ v 19 ∨ ¬ v 373 ∨ v 543 ∨ v 411 ∨ v 79 ∨ ¬ v 477 ∨ ¬ v 7 ∨ v 62 ∨ v 475 ∨ v 4 ∨ v 1 ∨ ¬ v 17 ∨ ¬ v 509 ∨ ¬ v 29 ∨ v 189 ∨ v 184 ∨ v 179 ∨ ¬ v 3 ∨ ¬ v 85 ∨ ¬ v 36 ∨ ¬ v 2 ∨ v 20 ∨ ¬ v 93 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b184 : ¬ v 184 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))))))
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b540 : ¬ v 540 := u3x0 h.g31.c2679 (neg2 b59) b1
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b281 : ¬ v 281 := u3x1 h.g29.c2562 (neg2 b509) b34
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b5 : v 5 := u3x2 h.g23.c2050 (neg2 b373) (neg2 b61)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b548 : ¬ v 548 := u3x0 h.g32.c2763 (neg2 b61) b19
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b578 : v 578 := u6x3 (d10201 v h) (neg2 b293) b20 b576 b575 (neg2 b93)
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b8 : v 8 := u26x0 (d12717 v h) (neg2 b359) b35 b548 (neg2 b5) (neg2 b444) (neg2 b59) b543 b411 b79 (neg2 b477) b413 b62 b475 b4 b1 (neg2 b17) (neg2 b509) (neg2 b29) b189 (neg2 b3) (neg2 b85) b20 (neg2 b102) (neg2 b60) (neg2 b84)
  have b192 : v 192 := u11x3 (d12697 v h) b79 (neg2 b7) (neg2 b8) b184 b179 b182 (neg2 b36) b194 (neg2 b60) b177
  have b6 : ¬ v 6 := u4x2 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b8)
  have b9 : ¬ v 9 := u5x0 (d6091 v h) (neg2 b8) (neg2 b2) (neg2 b5) (neg2 b3)
  have b38 : v 38 := u2x1 h.g11.c967 (neg2 b192)
  have b414 : v 414 := u5x2 (d10427 v h) (neg2 b61) b6 b413 b411
  have b542 : v 542 := u6x2 (d10133 v h) b9 (neg2 b299) b540 b539 (neg2 b84)
  have b12 : ¬ v 12 := u4x1 h.g3.c244 (neg2 b8) (neg2 b36) (neg2 b38)
  have b353 : v 353 := u2x1 h.g31.c2694 (neg2 b542)
  exact u3x3 h.g25.c2195 (neg2 b414) (neg2 b353) b12

theorem d12719 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 373 ∨ v 543 ∨ v 411 ∨ ¬ v 376 ∨ ¬ v 381 ∨ v 79 ∨ ¬ v 477 ∨ ¬ v 7 ∨ v 62 ∨ v 475 ∨ ¬ v 17 ∨ ¬ v 509 ∨ ¬ v 29 ∨ v 189 ∨ v 184 ∨ v 179 ∨ ¬ v 3 ∨ ¬ v 85 ∨ ¬ v 36 ∨ ¬ v 2 ∨ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b381 : v 381 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b184 : ¬ v 184 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))))))
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b457 : ¬ v 457 := u2x0 h.g27.c2351 (neg2 b293)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b444 : ¬ v 444 := u27x0 (d12718 v h) b19 (neg2 b373) b543 b411 b79 (neg2 b477) (neg2 b7) b62 b475 b4 b1 (neg2 b17) (neg2 b509) (neg2 b29) b189 b184 b179 (neg2 b3) (neg2 b85) (neg2 b36) (neg2 b2) b20 (neg2 b93) (neg2 b102) (neg2 b60) (neg2 b84)
  have b576 : v 576 := u8x4 (d6887 v h) (neg2 b378) (neg2 b93) b475 b444 b476 b19 b20
  have b61 : ¬ v 61 := u9x1 (d6513 v h) b19 b444 b443 b575 b20 b475 (neg2 b93) b476
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b458 : v 458 := u5x4 (d9932 v h) b61 (neg2 b378) b20 b457
  have b13 : v 13 := u3x2 h.g23.c2054 (neg2 b373) (neg2 b65)
  have b52 : v 52 := u2x1 h.g27.c2355 (neg2 b458)
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  have b55 : ¬ v 55 := u4x3 h.g1.c161 (neg2 b7) (neg2 b13) (neg2 b52)
  have b50 : ¬ v 50 := u4x2 h.g1.c149 (neg2 b2) (neg2 b7) (neg2 b52)
  have b470 : ¬ v 470 := u2x0 h.g27.c2388 b55
  have b518 : ¬ v 518 := u2x0 h.g30.c2596 b50
  have b469 : v 469 := u5x4 (d9944 v h) b61 (neg2 b381) b23 b470
  have b517 : v 517 := u5x3 (d9977 v h) (neg2 b60) (neg2 b376) b34 b518
  have b47 : v 47 := u2x1 h.g27.c2385 (neg2 b469)
  have b42 : v 42 := u2x1 h.g29.c2593 (neg2 b517)
  exact u4x4 h.g1.c124 (neg2 b2) (neg2 b13) (neg2 b42) (neg2 b47)

theorem d12720 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ v 79 ∨ ¬ v 7 ∨ v 62 ∨ v 475 ∨ ¬ v 17 ∨ v 184 ∨ v 179 ∨ ¬ v 3 ∨ ¬ v 85 ∨ ¬ v 2 ∨ v 20 ∨ ¬ v 18 ∨ ¬ v 60 ∨ v 177 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b184 : ¬ v 184 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b177 : ¬ v 177 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b72 : v 72 := u2x0 h.g8.c729 (neg2 b60)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b5 : ¬ v 5 := u4x1 h.g0.c36 (neg2 b2) (neg2 b18) (neg2 b19)
  have b6 : ¬ v 6 := u4x1 h.g2.c170 (neg2 b3) (neg2 b17) (neg2 b19)
  have b178 : v 178 := u6x5 (d9832 v h) b79 (neg2 b57) b179 b177 b5
  have b8 : v 8 := u8x3 (d12669 v h) b62 b475 b6 b544 b4 (neg2 b85) b20
  have b183 : v 183 := u6x3 (d9836 v h) b79 (neg2 b72) b184 b182 b6
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b14 : ¬ v 14 := u4x3 h.g0.c21 (neg2 b7) (neg2 b13) (neg2 b8)
  exact u2x2 h.g11.c942 (neg2 b183) b14

theorem d12721 (v : Nat → Prop) (h : Inputs v) : v 414 ∨ v 373 ∨ ¬ v 82 ∨ v 413 ∨ ¬ v 137 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b414 : ¬ v 414 := fun z => rejected (Or.inl z)
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inl z))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b375 : ¬ v 375 := u4x0 (d12480 v h) (neg2 b137) (neg2 b69) b414
  have b374 : ¬ v 374 := u5x2 (d10501 v h) b414 b413 (neg2 b69) (neg2 b137)
  exact u4x4 (d10296 v h) (neg2 b82) b374 b375 b373

theorem d12722 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ ¬ v 17 ∨ ¬ v 137 ∨ ¬ v 36 ∨ ¬ v 2 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b300 : ¬ v 300 := u2x0 h.g17.c1471 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b20 : ¬ v 20 := u6x0 (d12640 v h) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b509 : v 509 := u9x0 (d12707 v h) (neg2 b137) (neg2 b36) (neg2 b2) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b304 : ¬ v 304 := u7x0 (d12715 v h) b207 (neg2 b36) b208 (neg2 b102) b242 (neg2 b69)
  have b475 : ¬ v 475 := u9x0 (d12716 v h) (neg2 b17) b304 (neg2 b299) (neg2 b29) (neg2 b3) (neg2 b85) (neg2 b93) b300
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b89 : ¬ v 89 := u5x0 (d11592 v h) (neg2 b137) (neg2 b69) (neg2 b18) (neg2 b17)
  have b100 : ¬ v 100 := u5x0 (d10322 v h) b20 b208 b207 b206
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b7 : v 7 := u13x0 (d12714 v h) b62 (neg2 b17) (neg2 b509) (neg2 b137) (neg2 b36) (neg2 b2) b20 (neg2 b93) (neg2 b18) b124 (neg2 b60) (neg2 b69)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b281 : ¬ v 281 := u3x1 h.g29.c2562 (neg2 b509) b34
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b477 : v 477 := u7x0 (d10375 v h) b476 b475 (neg2 b509) b208 b207 b206
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b295 : v 295 := u6x2 (d10028 v h) b89 b298 (neg2 b293) b297 b294
  have b82 : v 82 := u2x1 h.g16.c1439 (neg2 b295)
  have b79 : ¬ v 79 := u3x1 h.g16.c1443 (neg2 b295) b20
  have b381 : v 381 := u2x0 h.g33.c2956 (neg2 b82)
  have b376 : v 376 := u2x0 h.g24.c2155 (neg2 b82)
  have b411 : ¬ v 411 := u2x0 h.g24.c2164 (neg2 b82)
  have b543 : ¬ v 543 := u2x0 h.g31.c2709 (neg2 b82)
  have b19 : ¬ v 19 := u15x0 (d12720 v h) b79 (neg2 b7) b62 b475 (neg2 b17) b184 b179 (neg2 b3) (neg2 b85) (neg2 b2) b20 (neg2 b18) (neg2 b60) b177
  have b373 : ¬ v 373 := u27x1 (d12719 v h) b19 b543 b411 (neg2 b376) (neg2 b381) b79 (neg2 b477) (neg2 b7) b62 b475 (neg2 b17) (neg2 b509) (neg2 b29) b189 b184 b179 (neg2 b3) (neg2 b85) (neg2 b36) (neg2 b2) b20 (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b84)
  have b414 : v 414 := u6x0 (d12721 v h) b373 (neg2 b82) b413 (neg2 b137) (neg2 b69)
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b546 : ¬ v 546 := u3x0 h.g31.c2737 (neg2 b329) b4
  have b614 : ¬ v 614 := u3x0 h.g39.c3454 (neg2 b329) b34
  have b8 : v 8 := u6x0 (d10136 v h) (neg2 b293) b546 b544 b543 (neg2 b85)
  have b10 : v 10 := u6x0 (d10139 v h) (neg2 b299) b546 b544 b543 (neg2 b85)
  have b37 : v 37 := u5x0 (d10275 v h) (neg2 b299) b614 b612 (neg2 b102)
  exact u4x4 h.g2.c243 (neg2 b8) (neg2 b10) (neg2 b36) (neg2 b37)

theorem d12723 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 137 ∨ ¬ v 36 ∨ ¬ v 2 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b20 : ¬ v 20 := u6x0 (d12640 v h) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b304 : ¬ v 304 := u7x0 (d12715 v h) b207 (neg2 b36) b208 (neg2 b102) b242 (neg2 b69)
  have b509 : v 509 := u9x0 (d12707 v h) (neg2 b137) (neg2 b36) (neg2 b2) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b300 : ¬ v 300 := u2x0 h.g17.c1471 (neg2 b60)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b89 : ¬ v 89 := u5x0 (d11592 v h) (neg2 b137) (neg2 b69) (neg2 b18) (neg2 b17)
  have b475 : ¬ v 475 := u9x0 (d12716 v h) (neg2 b17) b304 (neg2 b299) (neg2 b29) (neg2 b3) (neg2 b85) (neg2 b93) b300
  have b62 : v 62 := u10x0 (d12722 v h) (neg2 b17) (neg2 b137) (neg2 b36) (neg2 b2) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b293 : ¬ v 293 := u6x3 (d10028 v h) b89 b298 b295 b297 b294
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b476 : v 476 := u7x1 (d10375 v h) b477 b475 (neg2 b509) b208 b207 b206
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b21 : ¬ v 21 := u4x1 h.g3.c318 (neg2 b18) (neg2 b26) (neg2 b29)
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b25 : ¬ v 25 := u4x2 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b26)
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b445 : ¬ v 445 := u3x0 h.g26.c2312 (neg2 b299) b21
  have b374 : ¬ v 374 := u3x0 h.g23.c2060 (neg2 b299) b9
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b301 : v 301 := u6x2 (d10035 v h) b89 (neg2 b299) b300 b303 b304
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b82 : v 82 := u2x1 h.g17.c1484 (neg2 b301)
  have b375 : v 375 := u4x2 (d10296 v h) (neg2 b82) b374 b373
  have b443 : ¬ v 443 := u2x0 h.g26.c2290 (neg2 b82)
  have b575 : ¬ v 575 := u2x0 h.g34.c3047 (neg2 b82)
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b578 : v 578 := u6x3 (d10206 v h) b21 (neg2 b299) b576 b575 (neg2 b93)
  have b5 : v 5 := u3x2 h.g23.c2066 (neg2 b375) (neg2 b335)
  have b19 : v 19 := u3x2 h.g35.c3076 (neg2 b578) (neg2 b335)
  exact u4x4 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18) (neg2 b19)

theorem d12724 (v : Nat → Prop) (h : Inputs v) : ¬ v 373 ∨ v 11 ∨ v 539 ∨ v 7 ∨ ¬ v 293 ∨ v 476 ∨ v 475 ∨ v 17 ∨ ¬ v 2 ∨ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inl z))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b64 : ¬ v 64 := u3x1 h.g23.c2053 (neg2 b373) b11
  have b444 : ¬ v 444 := u3x0 h.g26.c2301 (neg2 b59) b17
  have b576 : ¬ v 576 := u3x0 h.g35.c3058 (neg2 b59) b17
  have b540 : ¬ v 540 := u2x0 h.g31.c2677 b64
  have b19 : v 19 := u9x8 (d5984 v h) b20 b475 (neg2 b93) b576 b444 b476 b443 b575
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b542 : v 542 := u6x2 (d10128 v h) b7 (neg2 b293) b540 b539 (neg2 b84)
  have b5 : ¬ v 5 := u4x1 h.g0.c36 (neg2 b2) (neg2 b18) (neg2 b19)
  exact u3x3 h.g31.c2697 (neg2 b542) (neg2 b335) b5

theorem d12725 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 293 ∨ v 476 ∨ ¬ v 378 ∨ v 17 ∨ v 207 ∨ ¬ v 2 ∨ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x0 (d10780 v h) b172 b17
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b98 : ¬ v 98 := u5x0 (d10323 v h) b7 b208 b207 b206
  have b539 : ¬ v 539 := u3x0 h.g30.c2673 (neg2 b378) b7
  have b295 : v 295 := u7x3 (d10030 v h) b7 (neg2 b84) b298 (neg2 b293) b297 b294
  have b374 : ¬ v 374 := u3x0 h.g23.c2059 (neg2 b293) b7
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b82 : v 82 := u2x1 h.g16.c1439 (neg2 b295)
  have b58 : ¬ v 58 := u3x1 h.g16.c1441 (neg2 b295) b7
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b11 : ¬ v 11 := u4x1 h.g0.c39 (neg2 b2) (neg2 b18) (neg2 b22)
  have b373 : ¬ v 373 := u13x0 (d12724 v h) b11 b539 b7 (neg2 b293) b476 b475 b17 (neg2 b2) b20 (neg2 b93) (neg2 b18) (neg2 b84)
  have b375 : v 375 := u4x2 (d10296 v h) (neg2 b82) b374 b373
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b353 : ¬ v 353 := u3x1 h.g23.c2069 (neg2 b375) b11
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b444 : v 444 := u4x3 (d10440 v h) b17 (neg2 b323) b445
  have b542 : ¬ v 542 := u2x0 h.g31.c2694 b353
  have b576 : v 576 := u6x2 (d10201 v h) (neg2 b293) b20 b578 b575 (neg2 b93)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b540 : v 540 := u6x3 (d10128 v h) b7 (neg2 b293) b542 b539 (neg2 b84)
  have b19 : ¬ v 19 := u5x2 (d11384 v h) (neg2 b540) (neg2 b61) (neg2 b18) (neg2 b60)
  exact u3x3 h.g35.c3060 (neg2 b576) (neg2 b61) b19

theorem d12726 (v : Nat → Prop) (h : Inputs v) : ¬ v 373 ∨ ¬ v 7 ∨ ¬ v 293 ∨ v 476 ∨ ¬ v 378 ∨ v 475 ∨ v 17 ∨ v 179 ∨ v 298 ∨ ¬ v 3 ∨ ¬ v 85 ∨ ¬ v 2 ∨ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 60 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b298 : ¬ v 298 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b457 : ¬ v 457 := u2x0 h.g27.c2351 (neg2 b293)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b444 : ¬ v 444 := u3x0 h.g26.c2301 (neg2 b59) b17
  have b576 : ¬ v 576 := u3x0 h.g35.c3058 (neg2 b59) b17
  have b19 : v 19 := u9x8 (d5984 v h) b20 b475 (neg2 b93) b576 b444 b476 b443 b575
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b578 : v 578 := u6x3 (d10201 v h) (neg2 b293) b20 b576 b575 (neg2 b93)
  have b5 : ¬ v 5 := u4x1 h.g0.c36 (neg2 b2) (neg2 b18) (neg2 b19)
  have b542 : ¬ v 542 := u3x0 h.g31.c2697 (neg2 b335) b5
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b61 : ¬ v 61 := u3x1 h.g23.c2050 (neg2 b373) b5
  have b23 : v 23 := u5x0 (d10348 v h) (neg2 b359) b445 b443 b444
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b458 : v 458 := u5x4 (d9932 v h) b61 (neg2 b378) b20 b457
  have b13 : ¬ v 13 := u4x1 h.g0.c40 (neg2 b2) (neg2 b18) (neg2 b23)
  have b539 : ¬ v 539 := u3x0 h.g30.c2672 (neg2 b377) b5
  have b52 : v 52 := u2x1 h.g27.c2355 (neg2 b458)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b79 : v 79 := u6x0 (d9832 v h) (neg2 b57) b179 b177 b5 b178
  have b295 : ¬ v 295 := u3x0 h.g16.c1443 (neg2 b79) b20
  have b8 : v 8 := u7x0 (d10032 v h) (neg2 b85) b298 b295 (neg2 b293) b297 b294
  have b1 : ¬ v 1 := u4x0 h.g0.c3 (neg2 b7) (neg2 b3) (neg2 b8)
  have b49 : ¬ v 49 := u4x2 h.g3.c283 (neg2 b3) (neg2 b8) (neg2 b52)
  have b540 : ¬ v 540 := u3x0 h.g31.c2679 (neg2 b59) b1
  have b450 : ¬ v 450 := u2x0 h.g26.c2333 b49
  have b287 : ¬ v 287 := u6x1 (d10129 v h) b5 b542 b540 b539 (neg2 b84)
  have b449 : v 449 := u4x1 (d9743 v h) (neg2 b59) b450 b17
  exact u2x2 h.g26.c2328 (neg2 b449) b287

theorem d12729 (v : Nat → Prop) (h : Inputs v) : v 614 ∨ v 612 ∨ ¬ v 477 ∨ ¬ v 509 ∨ ¬ v 102 := by
  apply Classical.byContradiction
  intro rejected
  have b614 : ¬ v 614 := fun z => rejected (Or.inl z)
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inl z))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b37 : v 37 := u5x0 (d10275 v h) (neg2 b299) b614 b612 (neg2 b102)
  exact u4x4 (d12327 v h) (neg2 b477) (neg2 b509) (neg2 b317) (neg2 b37)

theorem d12730 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ ¬ v 137 ∨ ¬ v 36 ∨ ¬ v 2 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b20 : ¬ v 20 := u6x0 (d12640 v h) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b17 : ¬ v 17 := u9x0 (d12723 v h) (neg2 b137) (neg2 b36) (neg2 b2) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x0 (d10780 v h) b172 b17
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b509 : v 509 := u9x0 (d12707 v h) (neg2 b137) (neg2 b36) (neg2 b2) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b100 : ¬ v 100 := u5x0 (d10322 v h) b20 b208 b207 b206
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b477 : v 477 := u7x0 (d10375 v h) b476 b475 (neg2 b509) b208 b207 b206
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b7 : v 7 := u12x0 (d12725 v h) (neg2 b293) b476 (neg2 b378) b17 b207 (neg2 b2) b20 (neg2 b93) (neg2 b18) (neg2 b60) (neg2 b69)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b281 : ¬ v 281 := u3x1 h.g29.c2562 (neg2 b509) b34
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b373 : ¬ v 373 := u17x0 (d12726 v h) (neg2 b7) (neg2 b293) b476 (neg2 b378) b475 b17 b179 b298 (neg2 b3) (neg2 b85) (neg2 b2) b20 (neg2 b93) (neg2 b18) (neg2 b60) (neg2 b84)
  have b614 : v 614 := u5x0 (d12729 v h) b612 (neg2 b477) (neg2 b509) (neg2 b102)
  have b329 : ¬ v 329 := u3x1 h.g39.c3454 (neg2 b614) b34
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b375 : ¬ v 375 := u4x0 (d12480 v h) (neg2 b137) (neg2 b69) b414
  have b374 : ¬ v 374 := u5x2 (d10501 v h) b414 b413 (neg2 b69) (neg2 b137)
  have b82 : ¬ v 82 := u6x2 (d12721 v h) b414 b373 b413 (neg2 b137) (neg2 b69)
  have b79 : ¬ v 79 := u4x0 (d10299 v h) b374 b375 b373
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b8 : ¬ v 8 := u11x2 (d12697 v h) b79 (neg2 b7) b192 b184 b179 b182 (neg2 b36) b194 (neg2 b60) b177
  exact u7x7 (d10032 v h) b8 (neg2 b85) b298 b295 (neg2 b293) b297 b294

theorem d12731 (v : Nat → Prop) (h : Inputs v) : v 476 ∨ v 612 ∨ ¬ v 62 ∨ v 475 ∨ v 443 ∨ v 575 ∨ ¬ v 509 ∨ v 207 ∨ v 20 ∨ ¬ v 93 ∨ ¬ v 102 ∨ v 206 := by
  apply Classical.byContradiction
  intro rejected
  have b476 : ¬ v 476 := fun z => rejected (Or.inl z)
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b19 : v 19 := u8x5 (d9531 v h) b20 (neg2 b93) b575 b476 b475 (neg2 b62) b443
  have b477 : v 477 := u7x0 (d10375 v h) b476 b475 (neg2 b509) b208 b207 b206
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b614 : v 614 := u5x0 (d12729 v h) b612 (neg2 b477) (neg2 b509) (neg2 b102)
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b578 : v 578 := u6x3 (d10201 v h) (neg2 b293) b20 b576 b575 (neg2 b93)
  have b39 : v 39 := u6x0 (d12628 v h) b576 (neg2 b614) b575 (neg2 b509) (neg2 b93)
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b35 : v 35 := u3x2 h.g39.c3455 (neg2 b614) (neg2 b335)
  have b23 : v 23 := u5x0 (d10348 v h) (neg2 b359) b445 b443 b444
  exact u4x4 h.g4.c353 (neg2 b19) (neg2 b23) (neg2 b35) (neg2 b39)

theorem d12732 (v : Nat → Prop) (h : Inputs v) : ¬ v 137 ∨ ¬ v 36 ∨ ¬ v 2 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b20 : ¬ v 20 := u6x0 (d12640 v h) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b300 : ¬ v 300 := u2x0 h.g17.c1471 (neg2 b60)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d11657 v h) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)
  have b100 : ¬ v 100 := u5x0 (d10322 v h) b20 b208 b207 b206
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b509 : v 509 := u9x0 (d12707 v h) (neg2 b137) (neg2 b36) (neg2 b2) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b304 : ¬ v 304 := u7x0 (d12715 v h) b207 (neg2 b36) b208 (neg2 b102) b242 (neg2 b69)
  have b17 : ¬ v 17 := u9x0 (d12723 v h) (neg2 b137) (neg2 b36) (neg2 b2) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x0 (d10780 v h) b172 b17
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b62 : v 62 := u9x0 (d12730 v h) (neg2 b137) (neg2 b36) (neg2 b2) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b7 : v 7 := u10x0 (d12704 v h) (neg2 b62) b17 (neg2 b137) (neg2 b2) b20 (neg2 b93) (neg2 b18) (neg2 b60) (neg2 b69)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b476 : v 476 := u12x0 (d12731 v h) b612 (neg2 b62) b475 b443 b575 (neg2 b509) b207 b20 (neg2 b93) (neg2 b102) b206
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b21 : ¬ v 21 := u4x1 h.g3.c318 (neg2 b18) (neg2 b26) (neg2 b29)
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b445 : ¬ v 445 := u3x0 h.g26.c2312 (neg2 b299) b21
  have b23 : v 23 := u8x5 (d12128 v h) (neg2 b299) b576 b444 b575 b443 b21 (neg2 b93)
  have b578 : v 578 := u6x3 (d10206 v h) b21 (neg2 b299) b576 b575 (neg2 b93)
  have b301 : v 301 := u7x3 (d10036 v h) b9 (neg2 b84) (neg2 b299) b300 b303 b304
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b13 : ¬ v 13 := u4x1 h.g0.c40 (neg2 b2) (neg2 b18) (neg2 b23)
  have b79 : ¬ v 79 := u3x1 h.g17.c1488 (neg2 b301) b21
  have b19 : v 19 := u3x2 h.g35.c3076 (neg2 b578) (neg2 b335)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b5 : ¬ v 5 := u4x1 h.g0.c36 (neg2 b2) (neg2 b18) (neg2 b19)
  exact u6x6 (d9832 v h) b79 (neg2 b57) b179 b177 b5 b178

theorem d12735 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ ¬ v 64 ∨ ¬ v 3 ∨ v 411 ∨ ¬ v 17 ∨ ¬ v 138 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b413 : ¬ v 413 := u3x1 (d10450 v h) (neg2 b444) (neg2 b138)
  have b414 : ¬ v 414 := u3x1 (d10453 v h) (neg2 b444) (neg2 b138)
  have b22 : v 22 := u3x2 h.g26.c2305 (neg2 b444) (neg2 b64)
  have b12 : v 12 := u5x1 (d10419 v h) (neg2 b64) b414 b413 b411
  exact u4x4 h.g2.c173 (neg2 b3) (neg2 b12) (neg2 b17) (neg2 b22)

theorem d12737 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ ¬ v 305 ∨ ¬ v 373 ∨ v 572 ∨ ¬ v 3 ∨ v 571 ∨ ¬ v 341 ∨ ¬ v 17 ∨ ¬ v 347 ∨ v 575 ∨ ¬ v 6 ∨ ¬ v 29 ∨ ¬ v 92 ∨ ¬ v 36 ∨ ¬ v 2 ∨ v 20 ∨ ¬ v 93 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b305 : v 305 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b572 : ¬ v 572 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b571 : ¬ v 571 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b578 : ¬ v 578 := u3x0 h.g35.c3077 (neg2 b341) b20
  have b5 : v 5 := u3x2 h.g23.c2050 (neg2 b373) (neg2 b61)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b22 : v 22 := u6x0 (d10202 v h) (neg2 b305) b576 b578 b575 (neg2 b93)
  have b12 : ¬ v 12 := u4x1 h.g2.c173 (neg2 b3) (neg2 b17) (neg2 b22)
  have b574 : v 574 := u6x2 (d10192 v h) b12 (neg2 b305) b572 b571 (neg2 b92)
  have b8 : v 8 := u3x2 h.g34.c3036 (neg2 b574) (neg2 b341)
  have b10 : v 10 := u3x2 h.g34.c3037 (neg2 b574) (neg2 b347)
  have b27 : v 27 := u9x5 (d9547 v h) b20 (neg2 b8) (neg2 b5) (neg2 b6) (neg2 b18) (neg2 b2) (neg2 b3) (neg2 b36)
  exact u4x4 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b27) (neg2 b29)

theorem d12738 (v : Nat → Prop) (h : Inputs v) : ¬ v 373 ∨ v 572 ∨ ¬ v 3 ∨ v 571 ∨ v 411 ∨ v 542 ∨ ¬ v 341 ∨ ¬ v 17 ∨ ¬ v 347 ∨ ¬ v 378 ∨ ¬ v 138 ∨ ¬ v 36 ∨ ¬ v 2 ∨ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b572 : ¬ v 572 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b571 : ¬ v 571 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b542 : ¬ v 542 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b458 : ¬ v 458 := u2x0 h.g27.c2354 (neg2 b341)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b207 : ¬ v 207 := u2x1 h.g41.c3767 (neg2 b138)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b29 : v 29 := u4x2 (d10535 v h) b208 (neg2 b138) b207
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b540 : ¬ v 540 := u3x0 h.g31.c2679 (neg2 b59) b1
  have b305 : v 305 := u5x2 (d11868 v h) b1 b542 (neg2 b84) (neg2 b59)
  have b61 : ¬ v 61 := u18x0 (d12737 v h) (neg2 b305) (neg2 b373) b572 (neg2 b3) b571 (neg2 b341) (neg2 b17) (neg2 b347) b575 (neg2 b6) (neg2 b29) (neg2 b92) (neg2 b36) (neg2 b2) b20 (neg2 b93) (neg2 b18)
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b457 : v 457 := u5x3 (d9932 v h) b61 (neg2 b378) b20 b458
  have b445 : v 445 := u5x2 (d10346 v h) (neg2 b341) b20 b443 b444
  have b576 : v 576 := u8x3 (d5982 v h) (neg2 b341) b20 (neg2 b93) b444 b443 b575 b19
  have b287 : v 287 := u2x1 h.g26.c2350 (neg2 b457)
  have b414 : ¬ v 414 := u3x0 (d10449 v h) (neg2 b138) (neg2 b445)
  have b22 : v 22 := u3x2 h.g26.c2313 (neg2 b445) (neg2 b305)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b5 : v 5 := u6x0 (d10129 v h) (neg2 b287) b542 b540 b539 (neg2 b84)
  have b12 : ¬ v 12 := u4x1 h.g2.c173 (neg2 b3) (neg2 b17) (neg2 b22)
  have b413 : v 413 := u7x3 (d12658 v h) (neg2 b65) (neg2 b5) (neg2 b373) b414 b411 (neg2 b6)
  exact u3x3 h.g24.c2187 (neg2 b413) (neg2 b305) b12

theorem d12739 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 571 ∨ v 411 ∨ ¬ v 341 ∨ v 7 ∨ ¬ v 17 ∨ ¬ v 347 ∨ v 476 ∨ ¬ v 378 ∨ v 475 ∨ ¬ v 138 ∨ ¬ v 36 ∨ ¬ v 2 ∨ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 60 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b571 : ¬ v 571 := fun z => rejected (Or.inr (Or.inl z))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b542 : ¬ v 542 := u3x0 h.g31.c2698 (neg2 b341) b7
  have b375 : ¬ v 375 := u3x0 h.g23.c2067 (neg2 b341) b7
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b207 : ¬ v 207 := u2x1 h.g41.c3767 (neg2 b138)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b29 : v 29 := u4x2 (d10535 v h) b208 (neg2 b138) b207
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b572 : ¬ v 572 := u3x0 h.g34.c3018 (neg2 b60) b4
  have b373 : ¬ v 373 := u17x0 (d12738 v h) b572 (neg2 b3) b571 b411 b542 (neg2 b341) (neg2 b17) (neg2 b347) (neg2 b378) (neg2 b138) (neg2 b36) (neg2 b2) b20 (neg2 b93) (neg2 b18) (neg2 b84)
  have b540 : v 540 := u8x3 (d12363 v h) b1 b475 b7 b373 b476 (neg2 b378) (neg2 b84)
  have b374 : v 374 := u5x2 (d10305 v h) b7 (neg2 b378) b375 b373
  have b64 : v 64 := u2x1 h.g31.c2677 (neg2 b540)
  have b444 : ¬ v 444 := u6x0 (d12735 v h) (neg2 b64) (neg2 b3) b411 (neg2 b17) (neg2 b138)
  have b445 : v 445 := u5x2 (d10346 v h) (neg2 b341) b20 b443 b444
  have b576 : v 576 := u8x3 (d5982 v h) (neg2 b341) b20 (neg2 b93) b444 b443 b575 b19
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b5 : v 5 := u3x2 h.g23.c2058 (neg2 b374) (neg2 b287)
  have b13 : v 13 := u3x2 h.g31.c2684 (neg2 b540) (neg2 b65)
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  have b311 : ¬ v 311 := u3x1 h.g26.c2314 (neg2 b445) b23
  have b574 : v 574 := u5x1 (d10191 v h) b311 b572 b571 (neg2 b92)
  have b8 : v 8 := u3x2 h.g34.c3036 (neg2 b574) (neg2 b341)
  have b10 : v 10 := u3x2 h.g34.c3037 (neg2 b574) (neg2 b347)
  have b27 : v 27 := u9x5 (d9547 v h) b20 (neg2 b8) (neg2 b5) (neg2 b6) (neg2 b18) (neg2 b2) (neg2 b3) (neg2 b36)
  exact u4x4 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b27) (neg2 b29)

theorem d12740 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ ¬ v 59 ∨ v 3 ∨ ¬ v 138 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b413 : ¬ v 413 := u3x1 (d10450 v h) (neg2 b444) (neg2 b138)
  have b414 : ¬ v 414 := u3x1 (d10453 v h) (neg2 b444) (neg2 b138)
  exact u4x4 (d10474 v h) (neg2 b59) b3 b414 b413

theorem d12741 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ v 21 ∨ ¬ v 10 ∨ ¬ v 8 ∨ ¬ v 379 ∨ v 458 ∨ v 462 ∨ ¬ v 378 ∨ v 20 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b458 : ¬ v 458 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b462 : ¬ v 462 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b457 : v 457 := u5x3 (d9932 v h) b61 (neg2 b378) b20 b458
  have b44 : v 44 := u2x1 h.g27.c2352 (neg2 b457)
  have b45 : ¬ v 45 := u4x3 h.g3.c271 (neg2 b8) (neg2 b10) (neg2 b44)
  have b461 : v 461 := u5x3 (d9936 v h) b61 (neg2 b379) b21 b462
  exact u2x2 h.g27.c2363 (neg2 b461) b45

theorem d12742 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 12 ∨ v 3 ∨ ¬ v 379 ∨ v 571 ∨ v 542 ∨ ¬ v 341 ∨ v 614 ∨ v 1 ∨ ¬ v 347 ∨ ¬ v 378 ∨ ¬ v 138 ∨ ¬ v 36 ∨ v 20 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b571 : ¬ v 571 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b542 : ¬ v 542 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b458 : ¬ v 458 := u2x0 h.g27.c2354 (neg2 b341)
  have b462 : ¬ v 462 := u2x0 h.g27.c2365 (neg2 b347)
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b305 : v 305 := u5x2 (d11868 v h) b1 b542 (neg2 b84) (neg2 b59)
  have b572 : ¬ v 572 := u3x0 h.g34.c3017 (neg2 b59) b3
  have b444 : ¬ v 444 := u4x0 (d12740 v h) (neg2 b59) b3 (neg2 b138)
  have b445 : v 445 := u5x2 (d10346 v h) (neg2 b341) b20 b443 b444
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b414 : ¬ v 414 := u3x0 (d10449 v h) (neg2 b138) (neg2 b445)
  have b22 : v 22 := u3x2 h.g26.c2313 (neg2 b445) (neg2 b305)
  have b413 : v 413 := u4x3 (d10474 v h) (neg2 b59) b3 b414
  have b4 : ¬ v 4 := u4x0 h.g2.c179 (neg2 b12) (neg2 b18) (neg2 b22)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b574 : v 574 := u6x2 (d10197 v h) (neg2 b281) b4 b572 b571 (neg2 b92)
  have b8 : v 8 := u3x2 h.g34.c3036 (neg2 b574) (neg2 b341)
  have b10 : v 10 := u3x2 h.g34.c3037 (neg2 b574) (neg2 b347)
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b21 : ¬ v 21 := u4x2 h.g2.c191 (neg2 b10) (neg2 b12) (neg2 b22)
  have b61 : v 61 := u9x0 (d12741 v h) b21 (neg2 b10) (neg2 b8) (neg2 b379) b458 b462 (neg2 b378) b20
  exact u5x5 (d11437 v h) b35 (neg2 b61) (neg2 b102) b614 (neg2 b287)

theorem d12743 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ ¬ v 275 ∨ ¬ v 540 ∨ ¬ v 12 ∨ v 3 ∨ v 578 ∨ v 542 ∨ ¬ v 341 ∨ v 614 ∨ v 1 ∨ v 575 ∨ ¬ v 6 ∨ ¬ v 92 ∨ ¬ v 36 ∨ ¬ v 2 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b540 : v 540 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b542 : ¬ v 542 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b64 : v 64 := u2x1 h.g31.c2677 (neg2 b540)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b22 : v 22 := u3x2 h.g26.c2305 (neg2 b444) (neg2 b64)
  have b19 : ¬ v 19 := u5x2 (d11384 v h) (neg2 b540) (neg2 b61) (neg2 b18) (neg2 b60)
  have b4 : ¬ v 4 := u4x0 h.g2.c179 (neg2 b12) (neg2 b18) (neg2 b22)
  have b572 : ¬ v 572 := u3x0 h.g34.c3018 (neg2 b60) b4
  have b574 : v 574 := u5x2 (d10481 v h) b3 (neg2 b275) b572 (neg2 b92)
  have b8 : v 8 := u3x2 h.g34.c3036 (neg2 b574) (neg2 b341)
  have b323 : ¬ v 323 := u3x1 h.g34.c3033 (neg2 b574) b3
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b410 : ¬ v 410 := u2x0 h.g24.c2145 b323
  exact u14x14 (d12673 v h) (neg2 b61) b578 b542 b614 b410 b19 b35 b575 b1 (neg2 b2) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b84)

theorem d12744 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ v 7 ∨ ¬ v 17 ∨ v 62 ∨ v 509 ∨ ¬ v 36 ∨ ¬ v 2 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b20 : ¬ v 20 := u6x0 (d12640 v h) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b137 : ¬ v 137 := u8x0 (d12732 v h) (neg2 b36) (neg2 b2) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b207 : ¬ v 207 := u2x1 h.g41.c3767 (neg2 b138)
  have b98 : ¬ v 98 := u5x0 (d10323 v h) b7 b208 b207 b206
  have b109 : ¬ v 109 := u2x0 h.g7.c653 b98
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b508 : ¬ v 508 := u6x2 (d10511 v h) b476 b475 b208 b207 b206
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b108 : ¬ v 108 := u2x0 h.g7.c651 (neg2 b92)
  have b29 : v 29 := u4x2 (d10535 v h) b208 (neg2 b138) b207
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b72 : v 72 := u2x0 h.g8.c729 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b614 : ¬ v 614 := u9x3 (d12646 v h) b475 b477 b476 b509 (neg2 b29) b207 b208 b206
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b375 : ¬ v 375 := u3x0 h.g23.c2067 (neg2 b341) b7
  have b542 : ¬ v 542 := u3x0 h.g31.c2698 (neg2 b341) b7
  have b578 : ¬ v 578 := u3x0 h.g35.c3077 (neg2 b341) b20
  have b343 : v 343 := u7x3 (d10086 v h) b7 (neg2 b84) b342 (neg2 b341) b345 b346
  have b83 : v 83 := u2x1 h.g20.c1811 (neg2 b343)
  have b58 : ¬ v 58 := u3x1 h.g20.c1813 (neg2 b343) b7
  have b411 : ¬ v 411 := u2x0 h.g24.c2165 (neg2 b83)
  have b571 : ¬ v 571 := u2x0 h.g34.c3007 (neg2 b83)
  have b379 : v 379 := u2x0 h.g29.c2534 (neg2 b83)
  have b3 : ¬ v 3 := u18x0 (d12739 v h) b571 b411 (neg2 b341) b7 (neg2 b17) (neg2 b347) b476 (neg2 b378) b475 (neg2 b138) (neg2 b36) (neg2 b2) b20 (neg2 b93) (neg2 b18) (neg2 b60) (neg2 b84)
  have b107 : v 107 := u6x5 (d9784 v h) b58 (neg2 b72) b109 b108 b3
  have b12 : v 12 := u2x1 h.g7.c649 (neg2 b107)
  have b59 : ¬ v 59 := u17x0 (d12742 v h) (neg2 b12) b3 (neg2 b379) b571 b542 (neg2 b341) b614 b1 (neg2 b347) (neg2 b378) (neg2 b138) (neg2 b36) b20 (neg2 b18) (neg2 b102) (neg2 b84)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b393 : v 393 := u5x2 (d9718 v h) b59 (neg2 b378) b394 b7
  have b540 : v 540 := u8x3 (d12363 v h) b1 b475 b7 b373 b476 (neg2 b378) (neg2 b84)
  have b374 : v 374 := u5x2 (d10305 v h) b7 (neg2 b378) b375 b373
  have b275 : v 275 := u2x1 h.g23.c2098 (neg2 b393)
  have b413 : ¬ v 413 := u3x0 h.g24.c2183 (neg2 b275) b3
  have b444 : ¬ v 444 := u20x0 (d12743 v h) (neg2 b275) (neg2 b540) (neg2 b12) b3 b578 b542 (neg2 b341) b614 b1 b575 (neg2 b6) (neg2 b92) (neg2 b36) (neg2 b2) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b84)
  have b445 : v 445 := u5x2 (d10346 v h) (neg2 b341) b20 b443 b444
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b414 : ¬ v 414 := u3x0 (d10449 v h) (neg2 b138) (neg2 b445)
  have b5 : v 5 := u3x2 h.g23.c2058 (neg2 b374) (neg2 b287)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b576 : v 576 := u8x3 (d5982 v h) (neg2 b341) b20 (neg2 b93) b444 b443 b575 b19
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b13 : v 13 := u3x2 h.g31.c2684 (neg2 b540) (neg2 b65)
  have b14 : v 14 := u5x1 (d10420 v h) (neg2 b65) b414 b413 b411
  exact u4x4 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6) (neg2 b14)

theorem d12745 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 19 ∨ ¬ v 293 ∨ ¬ v 347 ∨ v 575 ∨ v 443 ∨ v 20 ∨ ¬ v 93 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b444 : v 444 := u5x4 (d10345 v h) b21 (neg2 b347) b445 b443
  have b578 : ¬ v 578 := u3x0 h.g35.c3078 (neg2 b347) b21
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b576 : v 576 := u6x2 (d10201 v h) (neg2 b293) b20 b578 b575 (neg2 b93)
  exact u3x3 h.g35.c3060 (neg2 b576) (neg2 b61) b19

theorem d12746 (v : Nat → Prop) (h : Inputs v) : v 9 ∨ ¬ v 379 ∨ ¬ v 293 ∨ v 7 ∨ v 1 ∨ ¬ v 347 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : ¬ v 9 := fun z => rejected (Or.inl z)
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b374 : ¬ v 374 := u3x0 h.g23.c2059 (neg2 b293) b7
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b375 : ¬ v 375 := u3x0 h.g23.c2068 (neg2 b347) b9
  have b542 : ¬ v 542 := u3x0 h.g31.c2699 (neg2 b347) b9
  have b373 : v 373 := u5x4 (d10306 v h) b9 (neg2 b379) b374 b375
  have b540 : v 540 := u6x3 (d10128 v h) b7 (neg2 b293) b542 b539 (neg2 b84)
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  exact u3x3 h.g31.c2679 (neg2 b540) (neg2 b59) b1

theorem d12747 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 17 ∨ v 62 ∨ v 509 ∨ ¬ v 36 ∨ ¬ v 2 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b137 : ¬ v 137 := u8x0 (d12732 v h) (neg2 b36) (neg2 b2) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b207 : ¬ v 207 := u2x1 h.g41.c3767 (neg2 b138)
  have b20 : ¬ v 20 := u6x0 (d12640 v h) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b508 : ¬ v 508 := u6x2 (d10511 v h) b476 b475 b208 b207 b206
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b477 : v 477 := u12x0 (d12744 v h) b7 (neg2 b17) b62 b509 (neg2 b36) (neg2 b2) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b295 : v 295 := u7x3 (d10030 v h) b7 (neg2 b84) b298 (neg2 b293) b297 b294
  have b82 : v 82 := u2x1 h.g16.c1439 (neg2 b295)
  have b379 : v 379 := u2x0 h.g29.c2533 (neg2 b82)
  have b9 : v 9 := u7x0 (d12746 v h) (neg2 b379) (neg2 b293) b7 b1 (neg2 b347) (neg2 b84)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b444 : v 444 := u5x4 (d10345 v h) b21 (neg2 b347) b445 b443
  have b19 : v 19 := u8x1 (d12745 v h) b21 (neg2 b293) (neg2 b347) b575 b443 b20 (neg2 b93)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b5 : ¬ v 5 := u4x1 h.g0.c36 (neg2 b2) (neg2 b18) (neg2 b19)
  have b540 : ¬ v 540 := u5x0 (d11384 v h) (neg2 b61) (neg2 b19) (neg2 b18) (neg2 b60)
  have b373 : ¬ v 373 := u3x0 h.g23.c2050 (neg2 b61) b5
  exact u8x8 (d12363 v h) b1 b475 b7 b540 b373 b476 (neg2 b378) (neg2 b84)

theorem d12749 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ v 572 ∨ ¬ v 3 ∨ ¬ v 341 ∨ v 614 ∨ v 612 ∨ ¬ v 17 ∨ ¬ v 378 ∨ ¬ v 6 ∨ ¬ v 92 ∨ ¬ v 36 ∨ v 20 ∨ ¬ v 102 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b572 : ¬ v 572 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b458 : ¬ v 458 := u2x0 h.g27.c2354 (neg2 b341)
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b457 : v 457 := u5x3 (d9932 v h) b61 (neg2 b378) b20 b458
  have b445 : v 445 := u5x2 (d10346 v h) (neg2 b341) b20 b443 b444
  have b287 : v 287 := u2x1 h.g26.c2350 (neg2 b457)
  have b24 : v 24 := u3x2 h.g26.c2315 (neg2 b445) (neg2 b317)
  have b35 : v 35 := u5x0 (d10273 v h) (neg2 b287) b614 b612 (neg2 b102)
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b8 : ¬ v 8 := u4x1 h.g2.c238 (neg2 b6) (neg2 b35) (neg2 b36)
  have b571 : ¬ v 571 := u3x0 h.g34.c3011 (neg2 b378) b8
  have b574 : ¬ v 574 := u3x0 h.g34.c3036 (neg2 b341) b8
  exact u6x6 (d10194 v h) (neg2 b317) b16 b574 b572 b571 (neg2 b92)

theorem d12750 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 341 ∨ v 614 ∨ ¬ v 7 ∨ ¬ v 17 ∨ v 62 ∨ v 179 ∨ v 475 ∨ ¬ v 6 ∨ ¬ v 92 ∨ ¬ v 36 ∨ ¬ v 2 ∨ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b578 : ¬ v 578 := u3x0 h.g35.c3077 (neg2 b341) b20
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b318 : ¬ v 318 := u2x0 h.g18.c1608 (neg2 b60)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b572 : ¬ v 572 := u3x0 h.g34.c3018 (neg2 b60) b4
  have b61 : v 61 := u13x0 (d12749 v h) b572 (neg2 b3) (neg2 b341) b614 b612 (neg2 b17) (neg2 b378) (neg2 b6) (neg2 b92) (neg2 b36) b20 (neg2 b102)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b444 : v 444 := u9x2 (d6513 v h) b19 (neg2 b61) b443 b575 b20 b475 (neg2 b93) b476
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b24 : v 24 := u6x0 (d10205 v h) (neg2 b317) b576 b578 b575 (neg2 b93)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b39 : v 39 := u5x0 (d10277 v h) (neg2 b311) b614 b612 (neg2 b102)
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b13 : ¬ v 13 := u4x1 h.g1.c105 (neg2 b7) (neg2 b36) (neg2 b39)
  have b321 : ¬ v 321 := u3x0 h.g18.c1638 (neg2 b92) b16
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b319 : v 319 := u6x4 (d10059 v h) b15 (neg2 b84) (neg2 b317) b318 b321
  have b5 : v 5 := u6x4 (d9832 v h) b79 (neg2 b57) b179 b177 b178
  have b82 : v 82 := u2x1 h.g18.c1621 (neg2 b319)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b571 : ¬ v 571 := u2x0 h.g34.c3006 (neg2 b82)
  have b574 : ¬ v 574 := u3x0 h.g34.c3036 (neg2 b341) b8
  exact u6x6 (d10194 v h) (neg2 b317) b16 b574 b572 b571 (neg2 b92)

theorem d12751 (v : Nat → Prop) (h : Inputs v) : ¬ v 323 ∨ v 85 ∨ v 78 ∨ v 477 ∨ ¬ v 17 ∨ v 508 ∨ v 476 ∨ v 509 ∨ v 154 ∨ v 159 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b33 : v 33 := u4x1 (d10463 v h) (neg2 b323) b509 b508
  exact u10x10 (d12062 v h) b85 (neg2 b17) (neg2 b25) (neg2 b75) (neg2 b73) (neg2 b74) b78 (neg2 b33) b159 b154

theorem d12752 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ v 375 ∨ v 13 ∨ v 373 ∨ v 571 ∨ v 411 ∨ v 413 ∨ v 578 ∨ ¬ v 317 ∨ ¬ v 341 ∨ v 414 ∨ ¬ v 7 ∨ v 575 ∨ v 179 ∨ ¬ v 6 ∨ ¬ v 92 ∨ ¬ v 2 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 60 ∨ v 177 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inl z))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b571 : ¬ v 571 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b317 : v 317 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b177 : ¬ v 177 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b5 : v 5 := u6x4 (d9832 v h) b79 (neg2 b57) b179 b177 b178
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b572 : ¬ v 572 := u3x0 h.g34.c3018 (neg2 b60) b4
  have b574 : ¬ v 574 := u3x0 h.g34.c3036 (neg2 b341) b8
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b24 : v 24 := u6x0 (d10205 v h) (neg2 b317) b576 b578 b575 (neg2 b93)
  have b16 : v 16 := u6x1 (d10194 v h) (neg2 b317) b574 b572 b571 (neg2 b92)
  have b374 : ¬ v 374 := u3x0 h.g23.c2062 (neg2 b311) b13
  have b381 : ¬ v 381 := u5x1 (d10302 v h) b13 b374 b375 b373
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b23 : v 23 := u3x2 h.g26.c2306 (neg2 b444) (neg2 b65)
  have b14 : v 14 := u5x1 (d10420 v h) (neg2 b65) b414 b413 b411
  exact u4x4 h.g2.c196 (neg2 b14) (neg2 b16) (neg2 b23) (neg2 b24)

theorem d12753 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ ¬ v 17 ∨ v 62 ∨ v 509 ∨ ¬ v 36 ∨ ¬ v 2 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b336 : ¬ v 336 := u2x0 h.g20.c1753 (neg2 b60)
  have b137 : ¬ v 137 := u8x0 (d12732 v h) (neg2 b36) (neg2 b2) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b207 : ¬ v 207 := u2x1 h.g41.c3767 (neg2 b138)
  have b20 : ¬ v 20 := u6x0 (d12640 v h) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b508 : ¬ v 508 := u6x2 (d10511 v h) b476 b475 b208 b207 b206
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b339 : ¬ v 339 := u4x0 (d11567 v h) (neg2 b138) (neg2 b173) (neg2 b18)
  have b7 : v 7 := u11x0 (d12747 v h) (neg2 b17) b62 b509 (neg2 b36) (neg2 b2) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b414 : ¬ v 414 := u13x0 (d12350 v h) b509 b339 (neg2 b138) (neg2 b2) (neg2 b173) b443 b508 b34 (neg2 b36) (neg2 b102) b336 (neg2 b69)
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b100 : ¬ v 100 := u5x0 (d10322 v h) b20 b208 b207 b206
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b29 : v 29 := u4x2 (d10535 v h) b208 (neg2 b138) b207
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b614 : ¬ v 614 := u9x3 (d12646 v h) b475 b477 b476 b509 (neg2 b29) b207 b208 b206
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b281 : ¬ v 281 := u5x0 (d10278 v h) b34 b614 b612 (neg2 b102)
  have b578 : ¬ v 578 := u3x0 h.g35.c3077 (neg2 b341) b20
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b78 : ¬ v 78 := u3x0 (d8262 v h) b414 b413
  have b3 : ¬ v 3 := u18x0 (d12750 v h) (neg2 b341) b614 (neg2 b7) (neg2 b17) b62 b179 b475 (neg2 b6) (neg2 b92) (neg2 b36) (neg2 b2) b20 (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b84)
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b571 : ¬ v 571 := u2x0 (d8450 v h) b3
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b59 : ¬ v 59 := u4x0 (d10474 v h) b3 b414 b413
  have b157 : ¬ v 157 := u2x0 h.g9.c827 b85
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b158 : v 158 := u6x2 (d9820 v h) b78 (neg2 b75) b159 b157 b34
  have b39 : v 39 := u2x1 h.g9.c832 (neg2 b158)
  have b13 : ¬ v 13 := u4x1 h.g1.c105 (neg2 b7) (neg2 b36) (neg2 b39)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b323 : ¬ v 323 := u11x0 (d12751 v h) b85 b78 b477 (neg2 b17) b508 b476 b509 b154 b159 (neg2 b60)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b444 : ¬ v 444 := u21x0 (d12752 v h) b375 b13 b373 b571 b411 b413 b578 (neg2 b317) (neg2 b341) b414 (neg2 b7) b575 b179 (neg2 b6) (neg2 b92) (neg2 b2) (neg2 b93) (neg2 b18) (neg2 b60) b177
  have b445 : v 445 := u5x2 (d10346 v h) (neg2 b341) b20 b443 b444
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b24 : v 24 := u3x2 h.g26.c2315 (neg2 b445) (neg2 b317)
  have b35 : v 35 := u5x0 (d10273 v h) (neg2 b287) b614 b612 (neg2 b102)
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b5 : ¬ v 5 := u4x0 h.g1.c98 (neg2 b7) (neg2 b35) (neg2 b36)
  have b374 : ¬ v 374 := u3x0 h.g23.c2063 (neg2 b317) b15
  have b79 : v 79 := u6x0 (d9832 v h) (neg2 b57) b179 b177 b5 b178
  exact u4x4 (d10299 v h) (neg2 b79) b374 b375 b373

theorem d12754 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 477 ∨ v 414 ∨ ¬ v 7 ∨ ¬ v 17 ∨ v 508 ∨ v 575 ∨ v 443 ∨ v 509 ∨ v 119 ∨ v 507 ∨ ¬ v 29 ∨ ¬ v 173 ∨ ¬ v 92 ∨ ¬ v 36 ∨ ¬ v 2 ∨ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ v 124 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b572 : ¬ v 572 := u3x0 h.g34.c3018 (neg2 b60) b4
  have b21 : v 21 := u8x0 (d12745 v h) b19 (neg2 b293) (neg2 b347) b575 b443 b20 (neg2 b93)
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b375 : ¬ v 375 := u3x0 h.g23.c2068 (neg2 b347) b9
  have b281 : ¬ v 281 := u3x1 h.g28.c2436 (neg2 b477) b26
  have b275 : ¬ v 275 := u3x1 h.g28.c2435 (neg2 b477) b25
  have b574 : ¬ v 574 := u3x0 h.g34.c3037 (neg2 b347) b10
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b571 : ¬ v 571 := u5x0 (d8258 v h) b413 b414 b4 b10
  have b58 : ¬ v 58 := u3x0 (d9261 v h) b375 b374
  have b8 : v 8 := u6x0 (d10193 v h) (neg2 b293) b574 b572 b571 (neg2 b92)
  have b311 : v 311 := u5x0 (d10191 v h) b574 b572 b571 (neg2 b92)
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b5 : ¬ v 5 := u4x0 h.g0.c14 (neg2 b7) (neg2 b6) (neg2 b8)
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b31 : v 31 := u3x2 h.g28.c2440 (neg2 b477) (neg2 b311)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b335 : ¬ v 335 := u5x1 (d10121 v h) b35 b509 b508 b507
  have b23 : ¬ v 23 := u4x1 h.g4.c332 (neg2 b21) (neg2 b29) (neg2 b31)
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b444 : v 444 := u4x3 (d10342 v h) b335 b445 b443
  have b65 : ¬ v 65 := u3x1 h.g26.c2306 (neg2 b444) b23
  have b117 : v 117 := u6x3 (d9793 v h) b58 (neg2 b74) b119 b25 b118
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b576 : ¬ v 576 := u2x0 h.g35.c3056 b65
  have b30 : v 30 := u2x1 h.g7.c677 (neg2 b117)
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b578 : v 578 := u6x3 (d10201 v h) (neg2 b293) b20 b576 b575 (neg2 b93)
  have b39 : ¬ v 39 := u4x3 h.g5.c446 (neg2 b30) (neg2 b31) (neg2 b38)
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  exact u5x5 (d10125 v h) b39 (neg2 b359) b509 b508 b507

theorem d12755 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ v 157 ∨ v 152 ∨ v 3 ∨ ¬ v 477 ∨ ¬ v 7 ∨ ¬ v 17 ∨ ¬ v 347 ∨ v 575 ∨ v 443 ∨ v 154 ∨ v 179 ∨ ¬ v 138 ∨ ¬ v 36 ∨ ¬ v 2 ∨ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ v 159 ∨ ¬ v 60 ∨ v 177 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inl z))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b177 : ¬ v 177 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b207 : ¬ v 207 := u2x1 h.g41.c3767 (neg2 b138)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b29 : v 29 := u4x2 (d10535 v h) b208 (neg2 b138) b207
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b78 : ¬ v 78 := u3x1 (d12157 v h) (neg2 b138) (neg2 b444)
  have b59 : ¬ v 59 := u4x1 (d12740 v h) (neg2 b444) b3 (neg2 b138)
  have b158 : v 158 := u6x2 (d9820 v h) b78 (neg2 b75) b159 b157 b34
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b39 : v 39 := u2x1 h.g9.c832 (neg2 b158)
  have b13 : ¬ v 13 := u4x1 h.g1.c105 (neg2 b7) (neg2 b36) (neg2 b39)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b5 : v 5 := u6x4 (d9832 v h) b79 (neg2 b57) b179 b177 b178
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b21 : v 21 := u8x0 (d12745 v h) b19 (neg2 b293) (neg2 b347) b575 b443 b20 (neg2 b93)
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b375 : ¬ v 375 := u3x0 h.g23.c2068 (neg2 b347) b9
  have b153 : v 153 := u6x3 (d9817 v h) b78 (neg2 b74) b154 b152 b26
  have b275 : ¬ v 275 := u3x1 h.g28.c2435 (neg2 b477) b25
  have b31 : v 31 := u2x1 h.g9.c818 (neg2 b153)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b23 : ¬ v 23 := u4x1 h.g4.c332 (neg2 b21) (neg2 b29) (neg2 b31)
  have b381 : ¬ v 381 := u5x1 (d10302 v h) b13 b374 b375 b373
  have b65 : ¬ v 65 := u3x1 h.g26.c2306 (neg2 b444) b23
  exact u2x2 h.g33.c2950 b381 b65

theorem d12756 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 62 ∨ v 509 ∨ ¬ v 36 ∨ ¬ v 2 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b137 : ¬ v 137 := u8x0 (d12732 v h) (neg2 b36) (neg2 b2) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b207 : ¬ v 207 := u2x1 h.g41.c3767 (neg2 b138)
  have b20 : ¬ v 20 := u6x0 (d12640 v h) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b508 : ¬ v 508 := u6x2 (d10511 v h) b476 b475 b208 b207 b206
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b398 : ¬ v 398 := u2x0 h.g24.c2113 (neg2 b347)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b100 : ¬ v 100 := u5x0 (d10322 v h) b20 b208 b207 b206
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b108 : ¬ v 108 := u2x0 h.g7.c651 (neg2 b92)
  have b29 : v 29 := u4x2 (d10535 v h) b208 (neg2 b138) b207
  have b339 : ¬ v 339 := u4x0 (d11567 v h) (neg2 b138) (neg2 b173) (neg2 b18)
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b336 : ¬ v 336 := u2x0 h.g20.c1753 (neg2 b60)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b72 : v 72 := u2x0 h.g8.c729 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b7 : v 7 := u11x0 (d12747 v h) (neg2 b17) b62 b509 (neg2 b36) (neg2 b2) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b414 : ¬ v 414 := u13x0 (d12350 v h) b509 b339 (neg2 b138) (neg2 b2) (neg2 b173) b443 b508 b34 (neg2 b36) (neg2 b102) b336 (neg2 b69)
  have b477 : v 477 := u11x0 (d12753 v h) (neg2 b17) b62 b509 (neg2 b36) (neg2 b2) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b3 : ¬ v 3 := u21x0 (d12754 v h) (neg2 b477) b414 (neg2 b7) (neg2 b17) b508 b575 b443 b509 b119 b507 (neg2 b29) (neg2 b173) (neg2 b92) (neg2 b36) (neg2 b2) b20 (neg2 b93) (neg2 b18) b124 (neg2 b60)
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b152 : ¬ v 152 := u2x0 h.g9.c813 b85
  have b157 : ¬ v 157 := u2x0 h.g9.c827 b85
  have b444 : ¬ v 444 := u21x0 (d12755 v h) b157 b152 b3 (neg2 b477) (neg2 b7) (neg2 b17) (neg2 b347) b575 b443 b154 b179 (neg2 b138) (neg2 b36) (neg2 b2) b20 (neg2 b93) (neg2 b18) b159 (neg2 b60) b177
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b21 : v 21 := u5x0 (d10345 v h) (neg2 b347) b445 b443 b444
  have b35 : v 35 := u5x0 (d10121 v h) (neg2 b335) b509 b508 b507
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b8 : ¬ v 8 := u4x1 h.g2.c238 (neg2 b6) (neg2 b35) (neg2 b36)
  have b5 : ¬ v 5 := u4x0 h.g1.c98 (neg2 b7) (neg2 b35) (neg2 b36)
  have b98 : ¬ v 98 := u5x0 (d10004 v h) b9 b243 b242 b241
  have b375 : ¬ v 375 := u3x0 h.g23.c2068 (neg2 b347) b9
  have b275 : ¬ v 275 := u3x1 h.g28.c2435 (neg2 b477) b25
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b109 : ¬ v 109 := u2x0 h.g7.c653 b98
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b59 : ¬ v 59 := u4x0 (d10474 v h) b3 b414 b413
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b58 : ¬ v 58 := u3x0 (d9261 v h) b375 b374
  have b379 : ¬ v 379 := u5x1 (d9720 v h) b59 b9 b397 b398
  have b117 : v 117 := u6x3 (d9793 v h) b58 (neg2 b74) b119 b25 b118
  have b107 : v 107 := u6x5 (d9784 v h) b58 (neg2 b72) b109 b108 b3
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b30 : v 30 := u2x1 h.g7.c677 (neg2 b117)
  have b12 : v 12 := u2x1 h.g7.c649 (neg2 b107)
  have b10 : v 10 := u5x1 (d10426 v h) (neg2 b63) b414 b413 b411
  exact u4x4 h.g2.c219 (neg2 b10) (neg2 b12) (neg2 b29) (neg2 b30)

theorem d12757 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 17 ∨ v 476 ∨ ¬ v 378 ∨ ¬ v 138 ∨ ¬ v 2 ∨ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b207 : ¬ v 207 := u2x1 h.g41.c3767 (neg2 b138)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b98 : ¬ v 98 := u5x0 (d10323 v h) b7 b208 b207 b206
  have b539 : ¬ v 539 := u3x0 h.g30.c2673 (neg2 b378) b7
  have b293 : ¬ v 293 := u12x1 (d12725 v h) b7 b476 (neg2 b378) b17 b207 (neg2 b2) b20 (neg2 b93) (neg2 b18) (neg2 b60) (neg2 b69)
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b375 : ¬ v 375 := u3x0 h.g23.c2067 (neg2 b341) b7
  have b542 : ¬ v 542 := u3x0 h.g31.c2698 (neg2 b341) b7
  have b578 : ¬ v 578 := u3x0 h.g35.c3077 (neg2 b341) b20
  have b343 : v 343 := u7x3 (d10086 v h) b7 (neg2 b84) b342 (neg2 b341) b345 b346
  have b83 : v 83 := u2x1 h.g20.c1811 (neg2 b343)
  have b58 : ¬ v 58 := u3x1 h.g20.c1813 (neg2 b343) b7
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b11 : ¬ v 11 := u4x1 h.g0.c39 (neg2 b2) (neg2 b18) (neg2 b22)
  have b373 : ¬ v 373 := u9x0 (d12687 v h) b11 b542 (neg2 b341) b539 b17 b20 (neg2 b93) (neg2 b84)
  have b374 : v 374 := u4x1 (d10301 v h) (neg2 b83) b375 b373
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b305 : ¬ v 305 := u3x1 h.g23.c2061 (neg2 b374) b11
  have b445 : ¬ v 445 := u3x0 h.g26.c2309 (neg2 b275) b17
  have b576 : v 576 := u5x2 (d10482 v h) (neg2 b275) b17 b578 (neg2 b93)
  have b540 : v 540 := u5x2 (d10127 v h) b305 b542 b539 (neg2 b84)
  have b444 : v 444 := u5x4 (d10346 v h) (neg2 b341) b20 b445 b443
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b19 : v 19 := u3x2 h.g35.c3060 (neg2 b576) (neg2 b61)
  exact u5x5 (d11384 v h) (neg2 b540) (neg2 b61) (neg2 b19) (neg2 b18) (neg2 b60)

theorem d12758 (v : Nat → Prop) (h : Inputs v) : ¬ v 323 ∨ ¬ v 3 ∨ v 79 ∨ v 477 ∨ v 86 ∨ v 508 ∨ v 476 ∨ v 509 ∨ v 189 ∨ ¬ v 6 ∨ v 194 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b33 : v 33 := u4x1 (d10463 v h) (neg2 b323) b509 b508
  exact u9x9 (d12354 v h) (neg2 b25) b79 b189 (neg2 b3) (neg2 b6) (neg2 b33) b86 b194 (neg2 b60)

theorem d12759 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 444 ∨ v 578 ∨ v 614 ∨ v 612 ∨ ¬ v 7 ∨ v 575 ∨ ¬ v 36 ∨ ¬ v 2 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  have b39 : ¬ v 39 := u4x3 h.g1.c105 (neg2 b7) (neg2 b13) (neg2 b36)
  have b65 : ¬ v 65 := u3x1 h.g26.c2306 (neg2 b444) b23
  have b311 : ¬ v 311 := u5x1 (d10277 v h) b39 b614 b612 (neg2 b102)
  have b576 : ¬ v 576 := u2x0 h.g35.c3056 b65
  exact u5x5 (d10199 v h) b311 b576 b578 b575 (neg2 b93)

theorem d12760 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ v 373 ∨ v 578 ∨ ¬ v 341 ∨ v 614 ∨ v 477 ∨ v 414 ∨ ¬ v 7 ∨ v 86 ∨ ¬ v 347 ∨ v 508 ∨ v 575 ∨ v 476 ∨ ¬ v 378 ∨ v 509 ∨ v 189 ∨ v 184 ∨ v 179 ∨ ¬ v 6 ∨ ¬ v 29 ∨ ¬ v 92 ∨ ¬ v 36 ∨ ¬ v 2 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ v 177 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inl z))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b184 : ¬ v 184 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))
  have b177 : ¬ v 177 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))))))
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b281 : ¬ v 281 := u5x0 (d10278 v h) b34 b614 b612 (neg2 b102)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b8 : ¬ v 8 := u11x2 (d12697 v h) b79 (neg2 b7) b192 b184 b179 b182 (neg2 b36) b194 (neg2 b60) b177
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b571 : ¬ v 571 := u3x0 h.g34.c3011 (neg2 b378) b8
  have b13 : ¬ v 13 := u12x0 (d12759 v h) (neg2 b444) b578 b614 b612 (neg2 b7) b575 (neg2 b36) (neg2 b2) (neg2 b93) (neg2 b18) (neg2 b102)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b375 : v 375 := u21x1 (d12752 v h) (neg2 b444) b13 b373 b571 b411 b413 b578 (neg2 b317) (neg2 b341) b414 (neg2 b7) b575 b179 (neg2 b6) (neg2 b92) (neg2 b2) (neg2 b93) (neg2 b18) (neg2 b60) b177
  have b5 : v 5 := u6x4 (d9832 v h) b79 (neg2 b57) b179 b177 b178
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b9 : v 9 := u3x2 h.g23.c2068 (neg2 b375) (neg2 b347)
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b33 : v 33 := u4x1 (d10463 v h) (neg2 b323) b509 b508
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  exact u10x10 (d12050 v h) b86 b35 b27 (neg2 b25) (neg2 b75) (neg2 b74) b79 (neg2 b33) b194 b189

theorem d12761 (v : Nat → Prop) (h : Inputs v) : v 375 ∨ v 249 ∨ v 5 ∨ v 8 ∨ v 374 ∨ v 78 ∨ v 373 ∨ ¬ v 341 ∨ v 248 ∨ v 154 ∨ v 179 ∨ v 346 ∨ ¬ v 29 ∨ ¬ v 2 ∨ v 345 ∨ ¬ v 60 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b375 : ¬ v 375 := fun z => rejected (Or.inl z)
  have b249 : ¬ v 249 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b248 : ¬ v 248 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b346 : ¬ v 346 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b79 : ¬ v 79 := u4x0 (d10299 v h) b374 b375 b373
  have b83 : ¬ v 83 := u4x0 (d10301 v h) b374 b375 b373
  have b81 : ¬ v 81 := u4x0 (d10300 v h) b374 b375 b373
  have b178 : v 178 := u6x5 (d9832 v h) b79 (neg2 b57) b179 b177 b5
  have b343 : ¬ v 343 := u2x0 h.g20.c1811 b83
  have b9 : v 9 := u6x4 (d9880 v h) b81 (neg2 b57) b248 b249 b247
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b85 : ¬ v 85 := u7x1 (d10088 v h) b8 b342 b343 (neg2 b341) b345 b346
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b152 : ¬ v 152 := u2x0 h.g9.c813 b85
  have b153 : v 153 := u6x3 (d9817 v h) b78 (neg2 b74) b154 b152 b26
  exact u2x2 h.g9.c818 (neg2 b153) b31

theorem d12762 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ v 62 ∨ v 509 ∨ ¬ v 36 ∨ ¬ v 2 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b137 : ¬ v 137 := u8x0 (d12732 v h) (neg2 b36) (neg2 b2) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b20 : ¬ v 20 := u6x0 (d12640 v h) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b17 : ¬ v 17 := u10x0 (d12756 v h) b62 b509 (neg2 b36) (neg2 b2) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b7 : v 7 := u11x0 (d12757 v h) b17 b476 (neg2 b378) (neg2 b138) (neg2 b2) b20 (neg2 b93) (neg2 b18) (neg2 b60) (neg2 b69)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b95 : ¬ v 95 := u3x1 h.g9.c771 (neg2 b138) b34
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b336 : ¬ v 336 := u2x0 h.g20.c1753 (neg2 b60)
  have b207 : ¬ v 207 := u2x1 h.g41.c3767 (neg2 b138)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b508 : ¬ v 508 := u6x2 (d10511 v h) b476 b475 b208 b207 b206
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b339 : ¬ v 339 := u4x0 (d11567 v h) (neg2 b138) (neg2 b173) (neg2 b18)
  have b414 : ¬ v 414 := u13x0 (d12350 v h) b509 b339 (neg2 b138) (neg2 b2) (neg2 b173) b443 b508 b34 (neg2 b36) (neg2 b102) b336 (neg2 b69)
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b100 : ¬ v 100 := u5x0 (d10322 v h) b20 b208 b207 b206
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b29 : v 29 := u4x2 (d10535 v h) b208 (neg2 b138) b207
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b614 : ¬ v 614 := u9x3 (d12646 v h) b475 b477 b476 b509 (neg2 b29) b207 b208 b206
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b59 : ¬ v 59 := u13x1 (d12698 v h) b477 b612 b476 b475 b17 b509 (neg2 b29) b207 b20 (neg2 b93) (neg2 b102) b206
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b281 : ¬ v 281 := u5x0 (d10278 v h) b34 b614 b612 (neg2 b102)
  have b578 : ¬ v 578 := u3x0 h.g35.c3077 (neg2 b341) b20
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b78 : ¬ v 78 := u3x0 (d8262 v h) b414 b413
  have b444 : ¬ v 444 := u28x0 (d12760 v h) b373 b578 (neg2 b341) b614 b477 b414 (neg2 b7) b86 (neg2 b347) b508 b575 b476 (neg2 b378) b509 b189 b184 b179 (neg2 b6) (neg2 b29) (neg2 b92) (neg2 b36) (neg2 b2) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) b177
  have b445 : v 445 := u5x2 (d10346 v h) (neg2 b341) b20 b443 b444
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b275 : ¬ v 275 := u3x1 h.g26.c2309 (neg2 b445) b17
  have b24 : v 24 := u3x2 h.g26.c2315 (neg2 b445) (neg2 b317)
  have b35 : v 35 := u5x0 (d10273 v h) (neg2 b287) b614 b612 (neg2 b102)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b8 : ¬ v 8 := u4x1 h.g2.c238 (neg2 b6) (neg2 b35) (neg2 b36)
  have b5 : ¬ v 5 := u4x0 h.g1.c98 (neg2 b7) (neg2 b35) (neg2 b36)
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b375 : v 375 := u17x0 (d12761 v h) b249 b5 b8 b374 b78 b373 (neg2 b341) b248 b154 b179 b346 (neg2 b29) (neg2 b2) b345 (neg2 b60) (neg2 b84)
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b9 : v 9 := u3x2 h.g23.c2068 (neg2 b375) (neg2 b347)
  have b365 : ¬ v 365 := u3x1 h.g23.c2071 (neg2 b375) b15
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b33 : v 33 := u4x1 (d10463 v h) (neg2 b323) b509 b508
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b28 : ¬ v 28 := u4x2 h.g0.c75 (neg2 b7) (neg2 b9) (neg2 b29)
  have b610 : ¬ v 610 := u2x0 h.g38.c3411 b365
  have b27 : ¬ v 27 := u4x1 h.g5.c422 (neg2 b25) (neg2 b33) (neg2 b35)
  have b608 : ¬ v 608 := u3x0 h.g38.c3397 (neg2 b60) b26
  have b607 : ¬ v 607 := u3x0 h.g38.c3390 (neg2 b378) b28
  exact u6x6 (d10268 v h) b27 (neg2 b287) b610 b608 (neg2 b101) b607

theorem d12763 (v : Nat → Prop) (h : Inputs v) : ¬ v 576 ∨ v 411 ∨ v 413 ∨ ¬ v 444 ∨ v 414 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b576 : v 576 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inl z))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b19 : v 19 := u3x2 h.g35.c3060 (neg2 b576) (neg2 b61)
  have b23 : v 23 := u3x2 h.g26.c2306 (neg2 b444) (neg2 b65)
  have b14 : v 14 := u5x1 (d10420 v h) (neg2 b65) b414 b413 b411
  exact u4x4 h.g2.c185 (neg2 b6) (neg2 b14) (neg2 b19) (neg2 b23)

theorem d12764 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ ¬ v 293 ∨ v 414 ∨ ¬ v 7 ∨ v 192 ∨ v 187 ∨ v 182 ∨ v 508 ∨ v 476 ∨ ¬ v 378 ∨ v 509 ∨ v 189 ∨ v 184 ∨ v 179 ∨ v 475 ∨ v 507 ∨ ¬ v 101 ∨ ¬ v 138 ∨ ¬ v 36 ∨ ¬ v 2 ∨ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ v 194 ∨ ¬ v 60 ∨ v 177 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b182 : ¬ v 182 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b184 : ¬ v 184 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))
  have b177 : ¬ v 177 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))))
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b207 : ¬ v 207 := u2x1 h.g41.c3767 (neg2 b138)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b29 : v 29 := u4x2 (d10535 v h) b208 (neg2 b138) b207
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b413 : ¬ v 413 := u3x1 (d10450 v h) (neg2 b444) (neg2 b138)
  have b8 : ¬ v 8 := u11x2 (d12697 v h) b79 (neg2 b7) b192 b184 b179 b182 (neg2 b36) b194 (neg2 b60) b177
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b571 : ¬ v 571 := u3x0 h.g34.c3011 (neg2 b378) b8
  have b576 : ¬ v 576 := u6x0 (d12763 v h) b411 b413 (neg2 b444) b414 (neg2 b6)
  have b578 : v 578 := u6x3 (d10201 v h) (neg2 b293) b20 b576 b575 (neg2 b93)
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b21 : v 21 := u3x2 h.g35.c3078 (neg2 b578) (neg2 b347)
  have b39 : v 39 := u5x0 (d10125 v h) (neg2 b359) b509 b508 b507
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b13 : ¬ v 13 := u4x1 h.g1.c105 (neg2 b7) (neg2 b36) (neg2 b39)
  have b608 : ¬ v 608 := u3x0 h.g38.c3397 (neg2 b60) b26
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b5 : v 5 := u6x4 (d9832 v h) b79 (neg2 b57) b179 b177 b178
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b572 : ¬ v 572 := u3x0 h.g34.c3018 (neg2 b60) b4
  have b574 : v 574 := u6x2 (d10193 v h) b8 (neg2 b293) b572 b571 (neg2 b92)
  have b10 : v 10 := u3x2 h.g34.c3037 (neg2 b574) (neg2 b347)
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b188 : v 188 := u6x3 (d9841 v h) b79 (neg2 b74) b189 b187 b27
  have b31 : v 31 := u2x1 h.g11.c956 (neg2 b188)
  have b28 : ¬ v 28 := u4x0 h.g5.c441 (neg2 b31) (neg2 b36) (neg2 b39)
  have b607 : ¬ v 607 := u7x0 (d7308 v h) b26 (neg2 b2) (neg2 b5) b28 b27 b20
  have b610 : v 610 := u6x2 (d10264 v h) b28 (neg2 b293) b608 (neg2 b101) b607
  have b24 : v 24 := u11x0 (d6116 v h) b475 b607 b28 b575 b20 (neg2 b101) (neg2 b93) b576 b476 b608
  have b365 : v 365 := u2x1 h.g38.c3411 (neg2 b610)
  have b16 : ¬ v 16 := u4x1 h.g2.c193 (neg2 b10) (neg2 b21) (neg2 b24)
  exact u3x3 h.g34.c3039 (neg2 b574) (neg2 b365) b16

theorem d12765 (v : Nat → Prop) (h : Inputs v) : v 576 ∨ v 444 ∨ ¬ v 293 ∨ v 508 ∨ v 476 ∨ ¬ v 378 ∨ v 509 ∨ v 475 ∨ v 507 ∨ v 20 ∨ ¬ v 93 := by
  apply Classical.byContradiction
  intro rejected
  have b576 : ¬ v 576 := fun z => rejected (Or.inl z)
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b19 : v 19 := u8x6 (d6887 v h) (neg2 b378) (neg2 b93) b475 b444 b576 b476 b20
  exact u11x11 (d12705 v h) (neg2 b293) (neg2 b19) b508 b576 b444 b507 b443 b575 b509 b20 (neg2 b93)

theorem d12766 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ v 509 ∨ ¬ v 36 ∨ ¬ v 2 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b20 : ¬ v 20 := u6x0 (d12640 v h) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b137 : ¬ v 137 := u8x0 (d12732 v h) (neg2 b36) (neg2 b2) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b207 : ¬ v 207 := u2x1 h.g41.c3767 (neg2 b138)
  have b100 : ¬ v 100 := u5x0 (d10322 v h) b20 b208 b207 b206
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b339 : ¬ v 339 := u4x0 (d11567 v h) (neg2 b138) (neg2 b173) (neg2 b18)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b336 : ¬ v 336 := u2x0 h.g20.c1753 (neg2 b60)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b508 : ¬ v 508 := u6x2 (d10511 v h) b476 b475 b208 b207 b206
  have b17 : ¬ v 17 := u10x0 (d12756 v h) b62 b509 (neg2 b36) (neg2 b2) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b7 : v 7 := u11x0 (d12757 v h) b17 b476 (neg2 b378) (neg2 b138) (neg2 b2) b20 (neg2 b93) (neg2 b18) (neg2 b60) (neg2 b69)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b414 : ¬ v 414 := u13x0 (d12350 v h) b509 b339 (neg2 b138) (neg2 b2) (neg2 b173) b443 b508 b34 (neg2 b36) (neg2 b102) b336 (neg2 b69)
  have b477 : v 477 := u10x0 (d12762 v h) b62 b509 (neg2 b36) (neg2 b2) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b444 : ¬ v 444 := u26x0 (d12764 v h) (neg2 b293) b414 (neg2 b7) b192 b187 b182 b508 b476 (neg2 b378) b509 b189 b184 b179 b475 b507 (neg2 b101) (neg2 b138) (neg2 b36) (neg2 b2) b20 (neg2 b93) (neg2 b18) b194 (neg2 b60) b177
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b35 : v 35 := u5x0 (d10121 v h) (neg2 b335) b509 b508 b507
  have b8 : ¬ v 8 := u4x1 h.g2.c238 (neg2 b6) (neg2 b35) (neg2 b36)
  have b5 : ¬ v 5 := u4x0 h.g1.c98 (neg2 b7) (neg2 b35) (neg2 b36)
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b571 : ¬ v 571 := u3x0 h.g34.c3011 (neg2 b378) b8
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b576 : v 576 := u11x0 (d12765 v h) b444 (neg2 b293) b508 b476 (neg2 b378) b509 b475 b507 b20 (neg2 b93)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b79 : ¬ v 79 := u2x1 h.g35.c3057 (neg2 b576)
  have b14 : v 14 := u5x1 (d10420 v h) (neg2 b65) b414 b413 b411
  have b178 : v 178 := u6x5 (d9832 v h) b79 (neg2 b57) b179 b177 b5
  have b39 : ¬ v 39 := u4x3 h.g2.c241 (neg2 b6) (neg2 b14) (neg2 b35)
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b359 : ¬ v 359 := u5x1 (d10125 v h) b39 b509 b508 b507
  have b4 : ¬ v 4 := u4x2 h.g0.c12 (neg2 b2) (neg2 b13) (neg2 b14)
  have b574 : ¬ v 574 := u2x0 h.g34.c3032 b359
  have b572 : ¬ v 572 := u3x0 h.g34.c3018 (neg2 b60) b4
  exact u6x6 (d10193 v h) b8 (neg2 b293) b574 b572 b571 (neg2 b92)

theorem d12767 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 26 ∨ ¬ v 476 ∨ v 540 ∨ ¬ v 101 ∨ ¬ v 2 ∨ v 20 ∨ v 223 ∨ ¬ v 18 ∨ ¬ v 73 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b223 : ¬ v 223 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b25 : ¬ v 25 := u4x2 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b26)
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b607 : ¬ v 607 := u2x0 (d8418 v h) b25
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b32 : ¬ v 32 := u4x3 h.g3.c321 (neg2 b18) (neg2 b24) (neg2 b26)
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b608 : ¬ v 608 := u2x0 h.g38.c3394 b66
  have b365 : ¬ v 365 := u7x0 (d12670 v h) b540 (neg2 b382) b15 b59 b1 (neg2 b84)
  have b610 : ¬ v 610 := u2x0 h.g38.c3411 b365
  have b317 : v 317 := u5x0 (d10263 v h) b610 b608 (neg2 b101) b607
  have b409 : ¬ v 409 := u2x0 h.g24.c2143 (neg2 b317)
  have b542 : v 542 := u6x2 (d10134 v h) b15 (neg2 b317) b540 b539 (neg2 b84)
  have b410 : v 410 := u5x3 (d9726 v h) b59 (neg2 b382) b409 b15
  have b323 : ¬ v 323 := u3x1 h.g31.c2695 (neg2 b542) b1
  exact u2x2 h.g24.c2145 (neg2 b410) b323

theorem d12768 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 62 ∨ ¬ v 138 ∨ ¬ v 2 ∨ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3767 (neg2 b138)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b98 : ¬ v 98 := u5x0 (d10323 v h) b7 b208 b207 b206
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b293 : ¬ v 293 := u7x4 (d10030 v h) b7 (neg2 b84) b298 b295 b297 b294
  have b341 : ¬ v 341 := u7x4 (d10086 v h) b7 (neg2 b84) b342 b343 b345 b346
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b476 : v 476 := u4x2 (d10359 v h) b341 b477 b475
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b17 : ¬ v 17 := u11x0 (d12767 v h) (neg2 b26) (neg2 b476) b540 (neg2 b101) (neg2 b2) b20 b223 (neg2 b18) (neg2 b73) (neg2 b69)
  have b378 : ¬ v 378 := u15x0 (d12702 v h) (neg2 b26) b80 b373 b540 b7 b576 b444 b17 (neg2 b2) b20 (neg2 b93) (neg2 b18) (neg2 b60) (neg2 b69)
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b11 : ¬ v 11 := u4x1 h.g0.c39 (neg2 b2) (neg2 b18) (neg2 b22)
  have b30 : ¬ v 30 := u4x3 h.g3.c319 (neg2 b18) (neg2 b22) (neg2 b26)
  have b117 : ¬ v 117 := u2x0 h.g7.c677 b30
  have b64 : ¬ v 64 := u3x1 h.g28.c2431 (neg2 b476) b30
  have b380 : v 380 := u2x0 h.g30.c2653 b64
  have b1 : v 1 := u12x0 (d12703 v h) (neg2 b380) b11 b373 b540 b576 b444 b17 (neg2 b2) (neg2 b93) (neg2 b18) (neg2 b84)
  have b25 : ¬ v 25 := u4x2 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b26)
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b118 : v 118 := u6x5 (d9793 v h) b58 (neg2 b74) b119 b117 b25
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b94 : ¬ v 94 := u2x1 h.g8.c679 (neg2 b118)
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b214 : v 214 := u6x5 (d9856 v h) b80 (neg2 b57) b7 b213 b212
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  exact u2x2 h.g12.c1069 (neg2 b214) b15

theorem d12769 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ v 425 ∨ v 458 ∨ v 614 ∨ v 426 ∨ v 612 ∨ ¬ v 62 ∨ ¬ v 6 ∨ ¬ v 36 ∨ v 20 ∨ ¬ v 102 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b425 : ¬ v 425 := fun z => rejected (Or.inr (Or.inl z))
  have b458 : ¬ v 458 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b426 : ¬ v 426 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b457 : v 457 := u5x3 (d9933 v h) (neg2 b62) (neg2 b378) b20 b458
  have b8 : v 8 := u5x2 (d9909 v h) (neg2 b62) (neg2 b378) b426 b425
  have b287 : v 287 := u2x1 h.g26.c2350 (neg2 b457)
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  exact u5x5 (d10273 v h) b35 (neg2 b287) b614 b612 (neg2 b102)

theorem d12770 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 8 ∨ v 301 ∨ v 425 ∨ v 413 ∨ ¬ v 49 ∨ v 426 ∨ v 414 ∨ v 34 ∨ ¬ v 62 ∨ v 304 ∨ ¬ v 92 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b301 : ¬ v 301 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b425 : ¬ v 425 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b426 : ¬ v 426 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b304 : ¬ v 304 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b376 : v 376 := u5x1 (d9911 v h) (neg2 b62) b8 b426 b425
  have b50 : ¬ v 50 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b49)
  have b518 : ¬ v 518 := u2x0 h.g30.c2596 b50
  have b299 : ¬ v 299 := u17x3 (d12203 v h) b8 b301 (neg2 b62) b518 b426 b414 (neg2 b92) b425 b413 b304 (neg2 b17) b34 (neg2 b93) (neg2 b18) (neg2 b60) (neg2 b69)
  have b517 : ¬ v 517 := u2x0 h.g29.c2591 b299
  exact u5x5 (d9977 v h) (neg2 b60) (neg2 b376) b34 b517 b518

theorem d12771 (v : Nat → Prop) (h : Inputs v) : v 476 ∨ v 477 ∨ v 426 ∨ v 414 ∨ v 34 ∨ ¬ v 7 ∨ ¬ v 62 ∨ v 509 ∨ v 475 ∨ ¬ v 6 ∨ ¬ v 29 ∨ v 207 ∨ ¬ v 92 ∨ ¬ v 36 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b476 : ¬ v 476 := fun z => rejected (Or.inl z)
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inl z))
  have b426 : ¬ v 426 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b20 : ¬ v 20 := u6x0 (d12640 v h) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b100 : ¬ v 100 := u5x0 (d10322 v h) b20 b208 b207 b206
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b304 : ¬ v 304 := u7x0 (d12715 v h) b207 (neg2 b36) b208 (neg2 b102) b242 (neg2 b69)
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b614 : ¬ v 614 := u9x3 (d12646 v h) b475 b477 b476 b509 (neg2 b29) b207 b208 b206
  have b458 : ¬ v 458 := u2x0 h.g27.c2354 (neg2 b341)
  have b578 : ¬ v 578 := u3x0 h.g35.c3077 (neg2 b341) b20
  have b86 : ¬ v 86 := u7x1 (d10087 v h) b20 b342 b343 (neg2 b341) b345 b346
  have b90 : v 90 := u6x0 (d10084 v h) b342 b343 (neg2 b341) b345 b346
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b281 : ¬ v 281 := u5x0 (d10278 v h) b34 b614 b612 (neg2 b102)
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b49 : v 49 := u3x2 h.g7.c628 (neg2 b69) (neg2 b90)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b425 : ¬ v 425 := u2x0 h.g25.c2224 b281
  have b378 : ¬ v 378 := u11x0 (d12769 v h) b425 b458 b614 b426 b612 (neg2 b62) (neg2 b6) (neg2 b36) b20 (neg2 b102)
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b79 : ¬ v 79 := u2x1 h.g27.c2404 b378
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b8 : ¬ v 8 := u11x2 (d12697 v h) b79 (neg2 b7) b192 b184 b179 b182 (neg2 b36) b194 (neg2 b60) b177
  have b572 : ¬ v 572 := u3x0 h.g34.c3020 (neg2 b62) b8
  have b376 : v 376 := u5x1 (d9911 v h) (neg2 b62) b8 b426 b425
  have b574 : ¬ v 574 := u3x0 h.g34.c3036 (neg2 b341) b8
  have b17 : ¬ v 17 := u16x0 (d12770 v h) b8 b301 b425 b413 (neg2 b49) b426 b414 b34 (neg2 b62) b304 (neg2 b92) (neg2 b93) (neg2 b18) (neg2 b60) (neg2 b69)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b19 : v 19 := u8x5 (d9531 v h) b20 (neg2 b93) b575 b476 b475 (neg2 b62) b443
  have b24 : v 24 := u6x0 (d10205 v h) (neg2 b317) b576 b578 b575 (neg2 b93)
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b16 : ¬ v 16 := u4x1 h.g2.c186 (neg2 b6) (neg2 b19) (neg2 b24)
  have b571 : ¬ v 571 := u3x0 h.g34.c3009 (neg2 b376) b4
  exact u6x6 (d10194 v h) (neg2 b317) b16 b574 b572 b571 (neg2 b92)

theorem d12772 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 9 ∨ v 21 ∨ ¬ v 26 ∨ ¬ v 476 ∨ ¬ v 347 ∨ ¬ v 62 ∨ ¬ v 101 ∨ ¬ v 2 ∨ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 73 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b375 : ¬ v 375 := u3x0 h.g23.c2068 (neg2 b347) b9
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b540 : v 540 := u11x3 (d12767 v h) (neg2 b17) (neg2 b26) (neg2 b476) (neg2 b101) (neg2 b2) b20 b223 (neg2 b18) (neg2 b73) (neg2 b69)
  have b59 : ¬ v 59 := u3x1 h.g31.c2679 (neg2 b540) b1
  have b63 : ¬ v 63 := u3x1 h.g31.c2683 (neg2 b540) b9
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b443 : ¬ v 443 := u3x0 h.g26.c2295 (neg2 b379) b21
  have b575 : ¬ v 575 := u3x0 h.g35.c3053 (neg2 b379) b21
  have b374 : v 374 := u5x2 (d10306 v h) b9 (neg2 b379) b375 b373
  exact u10x10 (d10566 v h) (neg2 b62) (neg2 b374) (neg2 b347) b20 (neg2 b93) b443 b575 b21 (neg2 b2) (neg2 b18)

theorem d12773 (v : Nat → Prop) (h : Inputs v) : ¬ v 476 ∨ ¬ v 347 ∨ ¬ v 62 ∨ ¬ v 138 ∨ ¬ v 2 ∨ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b548 : ¬ v 548 := u3x0 h.g32.c2764 (neg2 b62) b20
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3767 (neg2 b138)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x2 (d10535 v h) b208 (neg2 b138) b207
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b21 : ¬ v 21 := u4x1 h.g3.c318 (neg2 b18) (neg2 b26) (neg2 b29)
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b578 : ¬ v 578 := u3x0 h.g35.c3078 (neg2 b347) b21
  have b550 : ¬ v 550 := u3x0 h.g32.c2781 (neg2 b347) b21
  have b98 : ¬ v 98 := u5x0 (d10004 v h) b9 b243 b242 b241
  have b375 : ¬ v 375 := u3x0 h.g23.c2068 (neg2 b347) b9
  have b542 : ¬ v 542 := u3x0 h.g31.c2699 (neg2 b347) b9
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b17 : ¬ v 17 := u14x0 (d12772 v h) b9 b21 (neg2 b26) (neg2 b476) (neg2 b347) (neg2 b62) (neg2 b101) (neg2 b2) b20 (neg2 b93) (neg2 b18) (neg2 b73) (neg2 b69)
  have b547 : ¬ v 547 := u2x0 (d8422 v h) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b374 : ¬ v 374 := u10x1 (d10566 v h) (neg2 b62) (neg2 b347) b20 (neg2 b93) b443 b575 b21 (neg2 b2) (neg2 b18)
  have b445 : v 445 := u5x2 (d10345 v h) b21 (neg2 b347) b443 b444
  have b23 : v 23 := u3x2 h.g26.c2314 (neg2 b445) (neg2 b311)
  have b58 : ¬ v 58 := u3x0 (d9261 v h) b375 b374
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b13 : ¬ v 13 := u4x1 h.g0.c40 (neg2 b2) (neg2 b18) (neg2 b23)
  have b31 : ¬ v 31 := u4x3 h.g3.c320 (neg2 b18) (neg2 b23) (neg2 b26)
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b19 : v 19 := u9x5 (d10629 v h) (neg2 b287) b576 b575 b550 b578 (neg2 b75) b548 b547
  have b539 : ¬ v 539 := u2x1 (d11127 v h) b13
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b540 : v 540 := u7x3 (d11388 v h) (neg2 b311) (neg2 b445) b539 b542 (neg2 b84) (neg2 b19)
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  have b11 : ¬ v 11 := u4x1 h.g0.c39 (neg2 b2) (neg2 b18) (neg2 b22)
  have b64 : v 64 := u2x1 h.g31.c2677 (neg2 b540)
  have b373 : v 373 := u5x4 (d10302 v h) b13 (neg2 b381) b374 b375
  exact u3x3 h.g23.c2053 (neg2 b373) (neg2 b64) b11

theorem d12774 (v : Nat → Prop) (h : Inputs v) : v 509 ∨ ¬ v 36 ∨ ¬ v 2 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : ¬ v 509 := fun z => rejected (Or.inl z)
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b20 : ¬ v 20 := u6x0 (d12640 v h) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b137 : ¬ v 137 := u8x0 (d12732 v h) (neg2 b36) (neg2 b2) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b207 : ¬ v 207 := u2x1 h.g41.c3767 (neg2 b138)
  have b100 : ¬ v 100 := u5x0 (d10322 v h) b20 b208 b207 b206
  have b199 : ¬ v 199 := u2x0 h.g11.c985 b100
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b29 : v 29 := u4x2 (d10535 v h) b208 (neg2 b138) b207
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b76 : v 76 := u2x0 h.g14.c1281 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b62 : v 62 := u9x0 (d12766 v h) b509 (neg2 b36) (neg2 b2) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b7 : v 7 := u9x0 (d12768 v h) (neg2 b62) (neg2 b138) (neg2 b2) b20 (neg2 b93) (neg2 b18) (neg2 b60) (neg2 b69)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b95 : ¬ v 95 := u3x1 h.g9.c771 (neg2 b138) b34
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b426 : ¬ v 426 := u2x0 h.g25.c2227 b329
  have b476 : ¬ v 476 := u10x0 (d12773 v h) (neg2 b347) (neg2 b62) (neg2 b138) (neg2 b2) b20 (neg2 b93) (neg2 b18) (neg2 b60) (neg2 b69)
  have b477 : v 477 := u19x1 (d12771 v h) b476 b426 b414 b34 (neg2 b7) (neg2 b62) b509 b475 (neg2 b6) (neg2 b29) b207 (neg2 b92) (neg2 b36) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b86 : ¬ v 86 := u7x1 (d10031 v h) b20 b298 b295 (neg2 b293) b297 b294
  have b89 : v 89 := u6x0 (d10028 v h) b298 b295 (neg2 b293) b297 b294
  have b378 : ¬ v 378 := u11x5 (d12765 v h) b576 b444 (neg2 b293) b508 b476 b509 b475 b507 b20 (neg2 b93)
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b197 : ¬ v 197 := u2x0 h.g11.c979 b86
  have b41 : v 41 := u3x2 h.g7.c627 (neg2 b69) (neg2 b89)
  have b78 : ¬ v 78 := u2x1 h.g27.c2403 b378
  have b79 : ¬ v 79 := u2x1 h.g27.c2404 b378
  have b81 : ¬ v 81 := u2x1 h.g27.c2406 b378
  have b8 : ¬ v 8 := u11x2 (d12697 v h) b79 (neg2 b7) b192 b184 b179 b182 (neg2 b36) b194 (neg2 b60) b177
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b85 : ¬ v 85 := u7x1 (d10032 v h) b8 b298 b295 (neg2 b293) b297 b294
  have b411 : v 411 := u5x4 (d10422 v h) (neg2 b62) b8 b414 b413
  have b157 : ¬ v 157 := u2x0 h.g9.c827 b85
  have b3 : v 3 := u2x1 (d8448 v h) (neg2 b411)
  have b158 : v 158 := u6x2 (d9820 v h) b78 (neg2 b75) b159 b157 b34
  have b43 : ¬ v 43 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b41)
  have b39 : v 39 := u2x1 h.g9.c832 (neg2 b158)
  have b198 : v 198 := u6x2 (d9848 v h) b79 (neg2 b76) b199 b197 b43
  have b13 : ¬ v 13 := u4x1 h.g1.c105 (neg2 b7) (neg2 b36) (neg2 b39)
  have b47 : v 47 := u2x1 h.g11.c984 (neg2 b198)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b33 : ¬ v 33 := u4x0 h.g6.c510 (neg2 b39) (neg2 b41) (neg2 b47)
  have b14 : ¬ v 14 := u4x1 h.g3.c258 (neg2 b3) (neg2 b41) (neg2 b47)
  have b5 : v 5 := u6x4 (d9832 v h) b79 (neg2 b57) b179 b177 b178
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b381 : ¬ v 381 := u3x1 h.g24.c2171 (neg2 b411) b14
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b575 : ¬ v 575 := u2x0 h.g34.c3041 b381
  have b443 : v 443 := u9x6 (d5984 v h) b20 b475 (neg2 b93) b576 b444 b476 b575 b19
  have b17 : ¬ v 17 := u12x8 (d4296 v h) b95 (neg2 b6) (neg2 b3) b252 (neg2 b5) b247 (neg2 b2) (neg2 b18) b257 b81 (neg2 b65)
  exact u2x2 (d8425 v h) b17 (neg2 b443)

theorem d12775 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ v 33 ∨ ¬ v 34 ∨ ¬ v 359 ∨ v 576 ∨ v 1 ∨ ¬ v 477 ∨ v 539 ∨ v 575 ∨ v 7 ∨ ¬ v 509 ∨ ¬ v 2 ∨ ¬ v 93 ∨ ¬ v 102 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b359 : v 359 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b540 : ¬ v 540 := u3x0 h.g31.c2679 (neg2 b59) b1
  have b612 : ¬ v 612 := u3x0 h.g39.c3437 (neg2 b59) b33
  have b542 : v 542 := u6x2 (d10128 v h) b7 (neg2 b293) b540 b539 (neg2 b84)
  have b614 : v 614 := u5x0 (d12729 v h) b612 (neg2 b477) (neg2 b509) (neg2 b102)
  have b13 : v 13 := u3x2 h.g31.c2700 (neg2 b542) (neg2 b359)
  have b39 : v 39 := u6x0 (d12628 v h) b576 (neg2 b614) b575 (neg2 b509) (neg2 b93)
  exact u4x4 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b34) (neg2 b39)

theorem d12776 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 359 ∨ ¬ v 444 ∨ v 571 ∨ v 411 ∨ ¬ v 381 ∨ ¬ v 17 ∨ ¬ v 477 ∨ v 575 ∨ v 476 ∨ ¬ v 378 ∨ v 7 ∨ ¬ v 509 ∨ v 475 ∨ ¬ v 138 ∨ ¬ v 2 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b359 : v 359 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b571 : ¬ v 571 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b381 : v 381 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b406 : ¬ v 406 := u2x0 h.g24.c2135 (neg2 b359)
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b414 : ¬ v 414 := u3x1 (d10453 v h) (neg2 b444) (neg2 b138)
  have b413 : ¬ v 413 := u3x1 (d10450 v h) (neg2 b444) (neg2 b138)
  have b576 : ¬ v 576 := u6x0 (d12763 v h) b411 b413 (neg2 b444) b414 (neg2 b6)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b539 : ¬ v 539 := u3x0 h.g30.c2673 (neg2 b378) b7
  have b33 : ¬ v 33 := u4x2 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b34)
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b405 : ¬ v 405 := u2x0 h.g24.c2131 b275
  have b59 : ¬ v 59 := u15x0 (d12775 v h) b33 (neg2 b34) (neg2 b359) b576 b1 (neg2 b477) b539 b575 b7 (neg2 b509) (neg2 b2) (neg2 b93) (neg2 b102) (neg2 b84)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b13 : v 13 := u5x4 (d9724 v h) b59 (neg2 b381) b406 b405
  have b394 : v 394 := u5x3 (d9718 v h) b59 (neg2 b378) b393 b7
  have b540 : v 540 := u8x3 (d12363 v h) b1 b475 b7 b373 b476 (neg2 b378) (neg2 b84)
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  have b39 : ¬ v 39 := u4x3 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b34)
  have b323 : v 323 := u2x1 h.g23.c2101 (neg2 b394)
  have b64 : v 64 := u2x1 h.g31.c2677 (neg2 b540)
  have b65 : ¬ v 65 := u3x1 h.g26.c2306 (neg2 b444) b23
  have b311 : ¬ v 311 := u3x1 h.g29.c2566 (neg2 b509) b39
  have b3 : ¬ v 3 := u6x2 (d12735 v h) (neg2 b444) (neg2 b64) b411 (neg2 b17) (neg2 b138)
  have b572 : ¬ v 572 := u2x0 h.g34.c3015 b65
  have b574 : v 574 := u5x1 (d10191 v h) b311 b572 b571 (neg2 b92)
  exact u3x3 h.g34.c3033 (neg2 b574) (neg2 b323) b3

theorem d12777 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ v 571 ∨ v 411 ∨ ¬ v 381 ∨ ¬ v 17 ∨ ¬ v 477 ∨ v 476 ∨ ¬ v 378 ∨ v 7 ∨ ¬ v 509 ∨ v 475 ∨ ¬ v 138 ∨ ¬ v 2 ∨ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b571 : ¬ v 571 := fun z => rejected (Or.inr (Or.inl z))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b381 : v 381 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b374 : ¬ v 374 := u3x0 h.g23.c2059 (neg2 b293) b7
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b539 : ¬ v 539 := u3x0 h.g30.c2673 (neg2 b378) b7
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b413 : ¬ v 413 := u3x1 (d10450 v h) (neg2 b444) (neg2 b138)
  have b414 : ¬ v 414 := u3x1 (d10453 v h) (neg2 b444) (neg2 b138)
  have b576 : ¬ v 576 := u6x0 (d12763 v h) b411 b413 (neg2 b444) b414 (neg2 b6)
  have b578 : v 578 := u6x3 (d10201 v h) (neg2 b293) b20 b576 b575 (neg2 b93)
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b34 : ¬ v 34 := u20x0 (d12776 v h) (neg2 b359) (neg2 b444) b571 b411 (neg2 b381) (neg2 b17) (neg2 b477) b575 b476 (neg2 b378) b7 (neg2 b509) b475 (neg2 b138) (neg2 b2) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b84)
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b614 : v 614 := u5x0 (d12729 v h) b612 (neg2 b477) (neg2 b509) (neg2 b102)
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b24 : v 24 := u3x2 h.g35.c3080 (neg2 b578) (neg2 b365)
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b542 : ¬ v 542 := u3x0 h.g31.c2701 (neg2 b365) b15
  have b375 : ¬ v 375 := u3x0 h.g23.c2071 (neg2 b365) b15
  have b540 : v 540 := u6x3 (d10128 v h) b7 (neg2 b293) b542 b539 (neg2 b84)
  have b373 : v 373 := u5x4 (d10305 v h) b7 (neg2 b378) b374 b375
  have b59 : ¬ v 59 := u3x1 h.g31.c2679 (neg2 b540) b1
  exact u2x2 h.g23.c2047 (neg2 b373) b59

theorem d12778 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ v 33 ∨ ¬ v 34 ∨ ¬ v 335 ∨ v 1 ∨ ¬ v 477 ∨ v 539 ∨ v 7 ∨ ¬ v 509 ∨ ¬ v 2 ∨ ¬ v 102 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b335 : v 335 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b540 : ¬ v 540 := u3x0 h.g31.c2679 (neg2 b59) b1
  have b612 : ¬ v 612 := u3x0 h.g39.c3437 (neg2 b59) b33
  have b542 : v 542 := u6x2 (d10128 v h) b7 (neg2 b293) b540 b539 (neg2 b84)
  have b614 : v 614 := u5x0 (d12729 v h) b612 (neg2 b477) (neg2 b509) (neg2 b102)
  have b5 : v 5 := u3x2 h.g31.c2697 (neg2 b542) (neg2 b335)
  have b35 : v 35 := u3x2 h.g39.c3455 (neg2 b614) (neg2 b335)
  exact u4x4 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34) (neg2 b35)

theorem d12779 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 444 ∨ ¬ v 377 ∨ ¬ v 17 ∨ ¬ v 477 ∨ v 476 ∨ ¬ v 378 ∨ v 7 ∨ ¬ v 509 ∨ v 475 ∨ ¬ v 2 ∨ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b390 : ¬ v 390 := u2x0 h.g23.c2091 (neg2 b335)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b539 : ¬ v 539 := u3x0 h.g30.c2673 (neg2 b378) b7
  have b33 : ¬ v 33 := u4x2 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b34)
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b59 : ¬ v 59 := u12x0 (d12778 v h) b33 (neg2 b34) (neg2 b335) b1 (neg2 b477) b539 b7 (neg2 b509) (neg2 b2) (neg2 b102) (neg2 b84)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b394 : v 394 := u5x3 (d9718 v h) b59 (neg2 b378) b393 b7
  have b5 : v 5 := u5x3 (d9716 v h) b59 (neg2 b377) b390 b389
  have b540 : v 540 := u8x3 (d12363 v h) b1 b475 b7 b373 b476 (neg2 b378) (neg2 b84)
  have b323 : v 323 := u2x1 h.g23.c2101 (neg2 b394)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b64 : v 64 := u2x1 h.g31.c2677 (neg2 b540)
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  have b576 : v 576 := u8x4 (d6887 v h) (neg2 b378) (neg2 b93) b475 b444 b476 b19 b20
  have b22 : v 22 := u3x2 h.g35.c3063 (neg2 b576) (neg2 b64)
  have b612 : v 612 := u5x1 (d12729 v h) b614 (neg2 b477) (neg2 b509) (neg2 b102)
  have b38 : ¬ v 38 := u4x3 h.g4.c347 (neg2 b18) (neg2 b22) (neg2 b34)
  exact u3x3 h.g39.c3442 (neg2 b612) (neg2 b64) b38

theorem d12780 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 36 ∨ ¬ v 2 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b509 : v 509 := u8x0 (d12774 v h) (neg2 b36) (neg2 b2) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b137 : ¬ v 137 := u8x0 (d12732 v h) (neg2 b36) (neg2 b2) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b207 : ¬ v 207 := u2x1 h.g41.c3767 (neg2 b138)
  have b20 : ¬ v 20 := u6x0 (d12640 v h) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b62 : ¬ v 62 := u9x1 (d12768 v h) b7 (neg2 b138) (neg2 b2) b20 (neg2 b93) (neg2 b18) (neg2 b60) (neg2 b69)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b539 : ¬ v 539 := u3x0 h.g30.c2673 (neg2 b378) b7
  have b477 : v 477 := u7x0 (d10375 v h) b476 b475 (neg2 b509) b208 b207 b206
  have b17 : v 17 := u11x1 (d12757 v h) b7 b476 (neg2 b378) (neg2 b138) (neg2 b2) b20 (neg2 b93) (neg2 b18) (neg2 b60) (neg2 b69)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b295 : v 295 := u7x3 (d10030 v h) b7 (neg2 b84) b298 (neg2 b293) b297 b294
  have b374 : ¬ v 374 := u3x0 h.g23.c2059 (neg2 b293) b7
  have b82 : v 82 := u2x1 h.g16.c1439 (neg2 b295)
  have b381 : v 381 := u2x0 h.g33.c2956 (neg2 b82)
  have b411 : ¬ v 411 := u2x0 h.g24.c2164 (neg2 b82)
  have b377 : v 377 := u2x0 h.g26.c2281 (neg2 b82)
  have b571 : ¬ v 571 := u2x0 h.g34.c3006 (neg2 b82)
  have b444 : ¬ v 444 := u19x0 (d12777 v h) b571 b411 (neg2 b381) (neg2 b17) (neg2 b477) b476 (neg2 b378) b7 (neg2 b509) b475 (neg2 b138) (neg2 b2) b20 (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b84)
  have b34 : ¬ v 34 := u16x0 (d12779 v h) b444 (neg2 b377) (neg2 b17) (neg2 b477) b476 (neg2 b378) b7 (neg2 b509) b475 (neg2 b2) b20 (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b84)
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b614 : v 614 := u5x0 (d12729 v h) b612 (neg2 b477) (neg2 b509) (neg2 b102)
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b24 : v 24 := u5x0 (d10349 v h) (neg2 b365) b445 b443 b444
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b542 : ¬ v 542 := u3x0 h.g31.c2701 (neg2 b365) b15
  have b375 : ¬ v 375 := u3x0 h.g23.c2071 (neg2 b365) b15
  have b540 : v 540 := u6x3 (d10128 v h) b7 (neg2 b293) b542 b539 (neg2 b84)
  have b373 : v 373 := u5x4 (d10305 v h) b7 (neg2 b378) b374 b375
  have b59 : ¬ v 59 := u3x1 h.g31.c2679 (neg2 b540) b1
  exact u2x2 h.g23.c2047 (neg2 b373) b59

theorem d12781 (v : Nat → Prop) (h : Inputs v) : ¬ v 476 ∨ ¬ v 299 ∨ v 179 ∨ v 304 ∨ ¬ v 29 ∨ ¬ v 2 ∨ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 60 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b304 : ¬ v 304 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b300 : ¬ v 300 := u2x0 h.g17.c1471 (neg2 b60)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b21 : ¬ v 21 := u4x1 h.g3.c318 (neg2 b18) (neg2 b26) (neg2 b29)
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b445 : ¬ v 445 := u3x0 h.g26.c2312 (neg2 b299) b21
  have b301 : v 301 := u7x3 (d10036 v h) b9 (neg2 b84) (neg2 b299) b300 b303 b304
  have b82 : v 82 := u2x1 h.g17.c1484 (neg2 b301)
  have b79 : ¬ v 79 := u3x1 h.g17.c1488 (neg2 b301) b21
  have b443 : ¬ v 443 := u2x0 h.g26.c2290 (neg2 b82)
  have b575 : ¬ v 575 := u2x0 h.g34.c3047 (neg2 b82)
  have b23 : v 23 := u8x5 (d12128 v h) (neg2 b299) b576 b444 b575 b443 b21 (neg2 b93)
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b578 : v 578 := u6x3 (d10206 v h) b21 (neg2 b299) b576 b575 (neg2 b93)
  have b13 : ¬ v 13 := u4x1 h.g0.c40 (neg2 b2) (neg2 b18) (neg2 b23)
  have b19 : v 19 := u3x2 h.g35.c3076 (neg2 b578) (neg2 b335)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b5 : ¬ v 5 := u4x1 h.g0.c36 (neg2 b2) (neg2 b18) (neg2 b19)
  exact u6x6 (d9832 v h) b79 (neg2 b57) b179 b177 b5 b178

theorem d12783 (v : Nat → Prop) (h : Inputs v) : v 540 ∨ v 152 ∨ v 542 ∨ ¬ v 39 ∨ v 539 ∨ v 78 ∨ ¬ v 477 ∨ ¬ v 509 ∨ v 154 ∨ ¬ v 29 ∨ ¬ v 2 ∨ ¬ v 74 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b540 : ¬ v 540 := fun z => rejected (Or.inl z)
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inl z))
  have b542 : ¬ v 542 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b305 : v 305 := u5x0 (d10127 v h) b542 b540 b539 (neg2 b84)
  have b9 : v 9 := u6x0 (d10133 v h) (neg2 b299) b542 b540 b539 (neg2 b84)
  have b38 : v 38 := u3x2 h.g29.c2565 (neg2 b509) (neg2 b305)
  have b30 : v 30 := u3x2 h.g28.c2439 (neg2 b477) (neg2 b305)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b31 : ¬ v 31 := u4x1 h.g5.c446 (neg2 b30) (neg2 b38) (neg2 b39)
  have b153 : v 153 := u6x3 (d9817 v h) b78 (neg2 b74) b154 b152 b26
  exact u2x2 h.g9.c818 (neg2 b153) b31

theorem d12784 (v : Nat → Prop) (h : Inputs v) : v 576 ∨ ¬ v 444 ∨ ¬ v 378 ∨ v 539 ∨ ¬ v 17 ∨ ¬ v 614 ∨ ¬ v 477 ∨ ¬ v 7 ∨ ¬ v 509 ∨ v 154 ∨ v 179 ∨ ¬ v 6 ∨ ¬ v 29 ∨ ¬ v 92 ∨ ¬ v 36 ∨ ¬ v 2 ∨ v 20 ∨ ¬ v 93 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b576 : ¬ v 576 := fun z => rejected (Or.inl z)
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b281 : ¬ v 281 := u3x1 h.g29.c2562 (neg2 b509) b34
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b329 : ¬ v 329 := u3x1 h.g39.c3454 (neg2 b614) b34
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b78 : ¬ v 78 := u3x0 (d8262 v h) b414 b413
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b578 : v 578 := u6x3 (d10201 v h) (neg2 b293) b20 b576 b575 (neg2 b93)
  have b39 : v 39 := u6x0 (d12628 v h) b576 (neg2 b614) b575 (neg2 b509) (neg2 b93)
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b24 : v 24 := u3x2 h.g35.c3080 (neg2 b578) (neg2 b365)
  have b13 : ¬ v 13 := u4x1 h.g1.c105 (neg2 b7) (neg2 b36) (neg2 b39)
  have b542 : ¬ v 542 := u3x0 h.g31.c2700 (neg2 b359) b13
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b5 : v 5 := u6x4 (d9832 v h) b79 (neg2 b57) b179 b177 b178
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b572 : ¬ v 572 := u3x0 h.g34.c3018 (neg2 b60) b4
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b571 : ¬ v 571 := u3x0 h.g34.c3011 (neg2 b378) b8
  have b574 : v 574 := u6x2 (d10193 v h) b8 (neg2 b293) b572 b571 (neg2 b92)
  have b16 : v 16 := u3x2 h.g34.c3039 (neg2 b574) (neg2 b365)
  have b3 : ¬ v 3 := u4x0 h.g2.c175 (neg2 b16) (neg2 b17) (neg2 b24)
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b152 : ¬ v 152 := u2x0 h.g9.c813 b85
  have b540 : v 540 := u13x0 (d12783 v h) b152 b542 (neg2 b39) b539 b78 (neg2 b477) (neg2 b509) b154 (neg2 b29) (neg2 b2) (neg2 b74) (neg2 b84)
  have b64 : v 64 := u2x1 h.g31.c2677 (neg2 b540)
  have b22 : v 22 := u3x2 h.g26.c2305 (neg2 b444) (neg2 b64)
  have b12 : v 12 := u5x1 (d10419 v h) (neg2 b64) b414 b413 b411
  exact u4x4 h.g2.c195 (neg2 b12) (neg2 b16) (neg2 b22) (neg2 b24)

theorem d12785 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ ¬ v 378 ∨ v 539 ∨ ¬ v 17 ∨ ¬ v 614 ∨ ¬ v 477 ∨ ¬ v 7 ∨ ¬ v 509 ∨ v 154 ∨ v 179 ∨ ¬ v 6 ∨ ¬ v 29 ∨ ¬ v 92 ∨ ¬ v 36 ∨ ¬ v 2 ∨ v 20 ∨ ¬ v 93 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b329 : ¬ v 329 := u3x1 h.g39.c3454 (neg2 b614) b34
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b281 : ¬ v 281 := u3x1 h.g29.c2562 (neg2 b509) b34
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b576 : v 576 := u20x0 (d12784 v h) (neg2 b444) (neg2 b378) b539 (neg2 b17) (neg2 b614) (neg2 b477) (neg2 b7) (neg2 b509) b154 b179 (neg2 b6) (neg2 b29) (neg2 b92) (neg2 b36) (neg2 b2) b20 (neg2 b93) (neg2 b60) (neg2 b69)
  have b411 : v 411 := u6x1 (d12763 v h) (neg2 b576) b413 (neg2 b444) b414 (neg2 b6)
  have b19 : v 19 := u3x2 h.g35.c3060 (neg2 b576) (neg2 b61)
  have b3 : v 3 := u2x1 (d8448 v h) (neg2 b411)
  exact u4x4 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17) (neg2 b19)

theorem d12786 (v : Nat → Prop) (h : Inputs v) : v 576 ∨ v 444 ∨ ¬ v 378 ∨ ¬ v 614 ∨ ¬ v 293 ∨ v 476 ∨ ¬ v 509 ∨ v 475 ∨ v 20 ∨ ¬ v 93 := by
  apply Classical.byContradiction
  intro rejected
  have b576 : ¬ v 576 := fun z => rejected (Or.inl z)
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b35 : v 35 := u3x2 h.g39.c3455 (neg2 b614) (neg2 b335)
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b19 : v 19 := u8x6 (d6887 v h) (neg2 b378) (neg2 b93) b475 b444 b576 b476 b20
  have b578 : v 578 := u6x3 (d10201 v h) (neg2 b293) b20 b576 b575 (neg2 b93)
  have b39 : v 39 := u6x0 (d12628 v h) b576 (neg2 b614) b575 (neg2 b509) (neg2 b93)
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b23 : ¬ v 23 := u4x1 h.g4.c353 (neg2 b19) (neg2 b35) (neg2 b39)
  exact u5x5 (d10348 v h) b23 (neg2 b359) b445 b443 b444

theorem d12787 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ v 539 ∨ ¬ v 17 ∨ ¬ v 614 ∨ ¬ v 477 ∨ v 476 ∨ ¬ v 7 ∨ ¬ v 509 ∨ v 154 ∨ v 179 ∨ v 475 ∨ ¬ v 6 ∨ ¬ v 29 ∨ ¬ v 92 ∨ ¬ v 36 ∨ ¬ v 2 ∨ v 20 ∨ ¬ v 93 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b329 : ¬ v 329 := u3x1 h.g39.c3454 (neg2 b614) b34
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b281 : ¬ v 281 := u3x1 h.g29.c2562 (neg2 b509) b34
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b444 : ¬ v 444 := u19x0 (d12785 v h) (neg2 b378) b539 (neg2 b17) (neg2 b614) (neg2 b477) (neg2 b7) (neg2 b509) b154 b179 (neg2 b6) (neg2 b29) (neg2 b92) (neg2 b36) (neg2 b2) b20 (neg2 b93) (neg2 b60) (neg2 b69)
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b35 : v 35 := u3x2 h.g39.c3455 (neg2 b614) (neg2 b335)
  have b8 : ¬ v 8 := u4x1 h.g2.c238 (neg2 b6) (neg2 b35) (neg2 b36)
  have b5 : ¬ v 5 := u4x0 h.g1.c98 (neg2 b7) (neg2 b35) (neg2 b36)
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b571 : ¬ v 571 := u3x0 h.g34.c3011 (neg2 b378) b8
  have b576 : v 576 := u10x0 (d12786 v h) b444 (neg2 b378) (neg2 b614) (neg2 b293) b476 (neg2 b509) b475 b20 (neg2 b93)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b79 : ¬ v 79 := u2x1 h.g35.c3057 (neg2 b576)
  have b14 : v 14 := u5x1 (d10420 v h) (neg2 b65) b414 b413 b411
  have b178 : v 178 := u6x5 (d9832 v h) b79 (neg2 b57) b179 b177 b5
  have b39 : ¬ v 39 := u4x3 h.g2.c241 (neg2 b6) (neg2 b14) (neg2 b35)
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b359 : ¬ v 359 := u3x1 h.g39.c3459 (neg2 b614) b39
  have b4 : ¬ v 4 := u4x2 h.g0.c12 (neg2 b2) (neg2 b13) (neg2 b14)
  have b574 : ¬ v 574 := u2x0 h.g34.c3032 b359
  have b572 : ¬ v 572 := u3x0 h.g34.c3018 (neg2 b60) b4
  exact u6x6 (d10193 v h) b8 (neg2 b293) b574 b572 b571 (neg2 b92)

theorem d12788 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 614 ∨ ¬ v 477 ∨ ¬ v 7 ∨ ¬ v 509 ∨ v 154 ∨ v 184 ∨ v 179 ∨ v 475 ∨ v 304 ∨ v 298 ∨ ¬ v 6 ∨ ¬ v 29 ∨ ¬ v 92 ∨ ¬ v 36 ∨ ¬ v 2 ∨ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ v 194 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b184 : ¬ v 184 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b304 : ¬ v 304 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b298 : ¬ v 298 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b329 : ¬ v 329 := u3x1 h.g39.c3454 (neg2 b614) b34
  have b426 : ¬ v 426 := u2x0 h.g25.c2227 b329
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b476 : ¬ v 476 := u11x0 (d12781 v h) (neg2 b299) b179 b304 (neg2 b29) (neg2 b2) b20 (neg2 b93) (neg2 b18) (neg2 b60) (neg2 b84)
  have b281 : ¬ v 281 := u3x1 h.g29.c2562 (neg2 b509) b34
  have b425 : ¬ v 425 := u2x0 h.g25.c2224 b281
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b366 : ¬ v 366 := u2x0 h.g22.c1980 (neg2 b60)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b378 : ¬ v 378 := u20x0 (d12787 v h) b539 (neg2 b17) (neg2 b614) (neg2 b477) b476 (neg2 b7) (neg2 b509) b154 b179 b475 (neg2 b6) (neg2 b29) (neg2 b92) (neg2 b36) (neg2 b2) b20 (neg2 b93) (neg2 b60) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b79 : ¬ v 79 := u2x1 h.g27.c2404 b378
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b86 : ¬ v 86 := u7x1 (d10031 v h) b20 b298 b295 (neg2 b293) b297 b294
  have b89 : v 89 := u6x0 (d10028 v h) b298 b295 (neg2 b293) b297 b294
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b41 : v 41 := u3x2 h.g7.c627 (neg2 b69) (neg2 b89)
  have b8 : ¬ v 8 := u11x2 (d12697 v h) b79 (neg2 b7) b192 b184 b179 b182 (neg2 b36) b194 (neg2 b60) b177
  have b42 : ¬ v 42 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b41)
  have b376 : v 376 := u5x1 (d9911 v h) (neg2 b62) b8 b426 b425
  have b49 : ¬ v 49 := u16x5 (d12770 v h) (neg2 b17) b8 b301 b425 b413 b426 b414 b34 (neg2 b62) b304 (neg2 b92) (neg2 b93) (neg2 b18) (neg2 b60) (neg2 b69)
  have b560 : ¬ v 560 := u3x0 h.g33.c2885 (neg2 b60) b42
  have b559 : ¬ v 559 := u3x0 h.g33.c2876 (neg2 b376) b42
  have b90 : ¬ v 90 := u3x1 h.g7.c628 (neg2 b69) b49
  have b48 : v 48 := u5x0 (d10174 v h) (neg2 b365) (neg2 b89) b559 b560
  have b369 : v 369 := u5x4 (d10112 v h) b90 (neg2 b365) b367 b366
  have b24 : ¬ v 24 := u4x1 h.g4.c371 (neg2 b17) (neg2 b41) (neg2 b48)
  exact u3x3 h.g22.c2011 (neg2 b369) (neg2 b93) b24

theorem d12790 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ ¬ v 16 ∨ ¬ v 24 ∨ v 411 ∨ ¬ v 444 ∨ v 414 ∨ v 413 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b22 : v 22 := u3x2 h.g26.c2305 (neg2 b444) (neg2 b64)
  have b12 : v 12 := u5x1 (d10419 v h) (neg2 b64) b414 b413 b411
  exact u4x4 h.g2.c195 (neg2 b12) (neg2 b16) (neg2 b22) (neg2 b24)

theorem d12791 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ ¬ v 378 ∨ v 192 ∨ v 182 ∨ v 17 ∨ ¬ v 614 ∨ ¬ v 293 ∨ ¬ v 7 ∨ ¬ v 509 ∨ v 184 ∨ v 179 ∨ ¬ v 6 ∨ ¬ v 92 ∨ ¬ v 36 ∨ ¬ v 2 ∨ v 20 ∨ ¬ v 93 ∨ v 194 ∨ ¬ v 60 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b182 : ¬ v 182 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b184 : ¬ v 184 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b329 : ¬ v 329 := u3x1 h.g39.c3454 (neg2 b614) b34
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b281 : ¬ v 281 := u3x1 h.g29.c2562 (neg2 b509) b34
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b8 : ¬ v 8 := u11x2 (d12697 v h) b79 (neg2 b7) b192 b184 b179 b182 (neg2 b36) b194 (neg2 b60) b177
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b571 : ¬ v 571 := u3x0 h.g34.c3011 (neg2 b378) b8
  have b576 : ¬ v 576 := u6x0 (d12763 v h) b411 b413 (neg2 b444) b414 (neg2 b6)
  have b578 : v 578 := u6x3 (d10201 v h) (neg2 b293) b20 b576 b575 (neg2 b93)
  have b39 : v 39 := u6x0 (d12628 v h) b576 (neg2 b614) b575 (neg2 b509) (neg2 b93)
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b24 : v 24 := u3x2 h.g35.c3080 (neg2 b578) (neg2 b365)
  have b323 : ¬ v 323 := u3x1 h.g35.c3074 (neg2 b578) b17
  have b13 : ¬ v 13 := u4x1 h.g1.c105 (neg2 b7) (neg2 b36) (neg2 b39)
  have b542 : ¬ v 542 := u3x0 h.g31.c2700 (neg2 b359) b13
  have b402 : ¬ v 402 := u2x0 h.g24.c2123 b323
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b539 : ¬ v 539 := u2x1 (d11127 v h) b13
  have b5 : v 5 := u6x4 (d9832 v h) b79 (neg2 b57) b179 b177 b178
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b572 : ¬ v 572 := u3x0 h.g34.c3018 (neg2 b60) b4
  have b574 : v 574 := u6x2 (d10193 v h) b8 (neg2 b293) b572 b571 (neg2 b92)
  have b16 : v 16 := u3x2 h.g34.c3039 (neg2 b574) (neg2 b365)
  have b64 : ¬ v 64 := u7x0 (d12790 v h) (neg2 b16) (neg2 b24) b411 (neg2 b444) b414 b413
  have b380 : v 380 := u2x0 h.g30.c2653 b64
  have b540 : ¬ v 540 := u2x0 h.g31.c2677 b64
  have b305 : v 305 := u5x0 (d10127 v h) b542 b540 b539 (neg2 b84)
  have b401 : ¬ v 401 := u2x0 h.g24.c2121 (neg2 b305)
  have b38 : v 38 := u3x2 h.g29.c2565 (neg2 b509) (neg2 b305)
  have b11 : v 11 := u5x2 (d9722 v h) b59 (neg2 b380) b401 b402
  exact u4x4 h.g1.c104 (neg2 b7) (neg2 b11) (neg2 b36) (neg2 b38)

theorem d12792 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 2 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b20 : ¬ v 20 := u6x0 (d12640 v h) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b137 : ¬ v 137 := u8x0 (d12732 v h) (neg2 b36) (neg2 b2) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b207 : ¬ v 207 := u2x1 h.g41.c3767 (neg2 b138)
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b29 : v 29 := u4x2 (d10535 v h) b208 (neg2 b138) b207
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b100 : ¬ v 100 := u5x0 (d10322 v h) b20 b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b304 : ¬ v 304 := u7x0 (d12715 v h) b207 (neg2 b36) b208 (neg2 b102) b242 (neg2 b69)
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b509 : v 509 := u8x0 (d12774 v h) (neg2 b36) (neg2 b2) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b7 : v 7 := u8x0 (d12780 v h) (neg2 b36) (neg2 b2) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b281 : ¬ v 281 := u3x1 h.g29.c2562 (neg2 b509) b34
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b476 : ¬ v 476 := u11x0 (d12781 v h) (neg2 b299) b179 b304 (neg2 b29) (neg2 b2) b20 (neg2 b93) (neg2 b18) (neg2 b60) (neg2 b84)
  have b477 : v 477 := u7x0 (d10375 v h) b476 b475 (neg2 b509) b208 b207 b206
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b614 : v 614 := u5x0 (d12729 v h) b612 (neg2 b477) (neg2 b509) (neg2 b102)
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b329 : ¬ v 329 := u3x1 h.g39.c3454 (neg2 b614) b34
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b17 : ¬ v 17 := u22x0 (d12788 v h) (neg2 b614) (neg2 b477) (neg2 b7) (neg2 b509) b154 b184 b179 b475 b304 b298 (neg2 b6) (neg2 b29) (neg2 b92) (neg2 b36) (neg2 b2) b20 (neg2 b93) (neg2 b18) b194 (neg2 b60) (neg2 b69)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b62 : ¬ v 62 := u12x2 (d12731 v h) b476 b612 b475 b443 b575 (neg2 b509) b207 b20 (neg2 b93) (neg2 b102) b206
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b444 : ¬ v 444 := u20x0 (d12791 v h) (neg2 b378) b192 b182 b17 (neg2 b614) (neg2 b293) (neg2 b7) (neg2 b509) b184 b179 (neg2 b6) (neg2 b92) (neg2 b36) (neg2 b2) b20 (neg2 b93) b194 (neg2 b60) (neg2 b84)
  have b576 : v 576 := u10x0 (d12786 v h) b444 (neg2 b378) (neg2 b614) (neg2 b293) b476 (neg2 b509) b475 b20 (neg2 b93)
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b79 : ¬ v 79 := u2x1 h.g35.c3057 (neg2 b576)
  have b35 : v 35 := u3x2 h.g39.c3455 (neg2 b614) (neg2 b335)
  have b8 : ¬ v 8 := u11x2 (d12697 v h) b79 (neg2 b7) b192 b184 b179 b182 (neg2 b36) b194 (neg2 b60) b177
  have b5 : ¬ v 5 := u4x0 h.g1.c98 (neg2 b7) (neg2 b35) (neg2 b36)
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b571 : ¬ v 571 := u3x0 h.g34.c3011 (neg2 b378) b8
  have b178 : v 178 := u6x5 (d9832 v h) b79 (neg2 b57) b179 b177 b5
  have b14 : v 14 := u5x1 (d10420 v h) (neg2 b65) b414 b413 b411
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b39 : ¬ v 39 := u4x3 h.g2.c241 (neg2 b6) (neg2 b14) (neg2 b35)
  have b4 : ¬ v 4 := u4x2 h.g0.c12 (neg2 b2) (neg2 b13) (neg2 b14)
  have b311 : ¬ v 311 := u3x1 h.g29.c2566 (neg2 b509) b39
  have b359 : ¬ v 359 := u3x1 h.g39.c3459 (neg2 b614) b39
  have b572 : ¬ v 572 := u3x0 h.g34.c3018 (neg2 b60) b4
  have b574 : v 574 := u5x1 (d10191 v h) b311 b572 b571 (neg2 b92)
  exact u2x2 h.g34.c3032 (neg2 b574) b359

theorem d12793 (v : Nat → Prop) (h : Inputs v) : ¬ v 207 ∨ v 20 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b207 : v 207 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b173 : ¬ v 173 := u2x0 h.g41.c3847 (neg2 b207)
  have b86 : ¬ v 86 := u3x1 h.g12.c1039 (neg2 b207) b20
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  exact u2x2 h.g10.c898 (neg2 b172) b86

theorem d12794 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 17 ∨ ¬ v 341 ∨ v 476 ∨ v 475 ∨ v 540 ∨ v 373 ∨ ¬ v 138 ∨ v 2 ∨ v 346 ∨ v 20 ∨ ¬ v 93 ∨ v 342 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b346 : ¬ v 346 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b578 : ¬ v 578 := u3x0 h.g35.c3077 (neg2 b341) b20
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b375 : ¬ v 375 := u3x0 h.g23.c2067 (neg2 b341) b7
  have b542 : ¬ v 542 := u3x0 h.g31.c2698 (neg2 b341) b7
  have b343 : v 343 := u7x3 (d10086 v h) b7 (neg2 b84) b342 (neg2 b341) b345 b346
  have b83 : v 83 := u2x1 h.g20.c1811 (neg2 b343)
  have b539 : ¬ v 539 := u2x0 h.g30.c2669 (neg2 b83)
  have b575 : ¬ v 575 := u2x0 h.g34.c3048 (neg2 b83)
  have b378 : v 378 := u2x0 h.g27.c2408 (neg2 b83)
  have b411 : ¬ v 411 := u2x0 h.g24.c2165 (neg2 b83)
  have b443 : ¬ v 443 := u2x0 h.g26.c2291 (neg2 b83)
  have b374 : v 374 := u4x1 (d10301 v h) (neg2 b83) b375 b373
  have b281 : ¬ v 281 := u6x0 (d10130 v h) b2 b542 b540 b539 (neg2 b84)
  have b305 : v 305 := u5x0 (d10127 v h) b542 b540 b539 (neg2 b84)
  have b1 : v 1 := u8x0 (d12363 v h) b475 b7 b540 b373 b476 (neg2 b378) (neg2 b84)
  have b11 : v 11 := u3x2 h.g23.c2061 (neg2 b374) (neg2 b305)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b576 : v 576 := u6x2 (d10202 v h) b22 (neg2 b305) b578 b575 (neg2 b93)
  have b445 : ¬ v 445 := u3x0 h.g26.c2313 (neg2 b305) b22
  have b444 : v 444 := u5x4 (d10346 v h) (neg2 b341) b20 b445 b443
  have b414 : ¬ v 414 := u3x1 (d10453 v h) (neg2 b444) (neg2 b138)
  exact u6x6 (d12763 v h) (neg2 b576) b411 b413 (neg2 b444) b414 (neg2 b6)

theorem d12795 (v : Nat → Prop) (h : Inputs v) : v 612 ∨ v 375 ∨ v 33 ∨ ¬ v 34 ∨ ¬ v 311 ∨ ¬ v 444 ∨ ¬ v 7 ∨ v 614 ∨ v 373 ∨ ¬ v 36 ∨ ¬ v 18 ∨ ¬ v 102 := by
  apply Classical.byContradiction
  intro rejected
  have b612 : ¬ v 612 := fun z => rejected (Or.inl z)
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b311 : v 311 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b275 : ¬ v 275 := u5x0 (d10274 v h) b33 b614 b612 (neg2 b102)
  have b39 : v 39 := u5x0 (d10277 v h) (neg2 b311) b614 b612 (neg2 b102)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b13 : ¬ v 13 := u4x1 h.g1.c105 (neg2 b7) (neg2 b36) (neg2 b39)
  have b23 : ¬ v 23 := u4x1 h.g4.c348 (neg2 b18) (neg2 b34) (neg2 b39)
  have b381 : ¬ v 381 := u5x1 (d10302 v h) b13 b374 b375 b373
  have b65 : ¬ v 65 := u3x1 h.g26.c2306 (neg2 b444) b23
  exact u2x2 h.g33.c2950 b381 b65

theorem d12796 (v : Nat → Prop) (h : Inputs v) : v 411 ∨ v 572 ∨ v 574 ∨ v 571 ∨ v 4 ∨ ¬ v 66 ∨ v 375 ∨ v 402 ∨ v 33 ∨ v 414 ∨ v 413 ∨ ¬ v 444 ∨ ¬ v 7 ∨ ¬ v 17 ∨ v 123 ∨ ¬ v 92 ∨ ¬ v 36 ∨ v 124 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b411 : ¬ v 411 := fun z => rejected (Or.inl z)
  have b572 : ¬ v 572 := fun z => rejected (Or.inr (Or.inl z))
  have b574 : ¬ v 574 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b571 : ¬ v 571 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b402 : ¬ v 402 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b24 : v 24 := u3x2 h.g26.c2307 (neg2 b444) (neg2 b66)
  have b16 : v 16 := u5x1 (d10421 v h) (neg2 b66) b414 b413 b411
  have b3 : ¬ v 3 := u4x0 h.g2.c175 (neg2 b16) (neg2 b17) (neg2 b24)
  have b64 : ¬ v 64 := u7x0 (d12790 v h) (neg2 b16) (neg2 b24) b411 (neg2 b444) b414 b413
  have b380 : v 380 := u2x0 h.g30.c2653 b64
  have b275 : ¬ v 275 := u5x1 (d10481 v h) b3 b574 b572 (neg2 b92)
  have b11 : v 11 := u10x7 (d11380 v h) b572 (neg2 b92) b402 b574 b4 b414 b3 b571 (neg2 b380)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b38 : ¬ v 38 := u4x3 h.g1.c104 (neg2 b7) (neg2 b11) (neg2 b36)
  have b58 : ¬ v 58 := u3x0 (d9261 v h) b375 b374
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  exact u6x6 (d9796 v h) b58 (neg2 b75) b124 b33 b123 b122

theorem d12797 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 311 ∨ v 414 ∨ v 413 ∨ ¬ v 444 ∨ ¬ v 378 ∨ ¬ v 7 ∨ ¬ v 17 ∨ v 614 ∨ ¬ v 341 ∨ v 508 ∨ v 509 ∨ ¬ v 6 ∨ v 123 ∨ ¬ v 92 ∨ v 373 ∨ ¬ v 36 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b311 : v 311 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b33 : ¬ v 33 := u4x2 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b34)
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b402 : ¬ v 402 := u2x0 h.g24.c2123 b323
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b612 : v 612 := u12x0 (d12795 v h) b375 b33 (neg2 b34) (neg2 b311) (neg2 b444) (neg2 b7) b614 b373 (neg2 b36) (neg2 b18) (neg2 b102)
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b35 : v 35 := u3x2 h.g39.c3439 (neg2 b612) (neg2 b61)
  have b8 : ¬ v 8 := u4x1 h.g2.c238 (neg2 b6) (neg2 b35) (neg2 b36)
  have b4 : ¬ v 4 := u4x0 h.g2.c232 (neg2 b6) (neg2 b34) (neg2 b35)
  have b571 : ¬ v 571 := u3x0 h.g34.c3011 (neg2 b378) b8
  have b574 : ¬ v 574 := u3x0 h.g34.c3036 (neg2 b341) b8
  have b572 : ¬ v 572 := u3x0 h.g34.c3018 (neg2 b60) b4
  have b411 : v 411 := u19x0 (d12796 v h) b572 b574 b571 b4 (neg2 b66) b375 b402 b33 b414 b413 (neg2 b444) (neg2 b7) (neg2 b17) b123 (neg2 b92) (neg2 b36) b124 (neg2 b75)
  exact u3x3 h.g24.c2168 (neg2 b411) (neg2 b378) b8

theorem d12798 (v : Nat → Prop) (h : Inputs v) : ¬ v 311 ∨ ¬ v 444 ∨ ¬ v 378 ∨ ¬ v 7 ∨ ¬ v 17 ∨ v 614 ∨ ¬ v 341 ∨ v 508 ∨ v 509 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b311 : v 311 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b20 : ¬ v 20 := u6x0 (d12640 v h) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b2 : ¬ v 2 := u7x1 (d12792 v h) (neg2 b36) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b138 : v 138 := u4x1 (d11432 v h) b2 (neg2 b84) b136
  have b414 : ¬ v 414 := u3x1 (d10453 v h) (neg2 b444) (neg2 b138)
  have b78 : ¬ v 78 := u3x1 (d12157 v h) (neg2 b138) (neg2 b444)
  have b413 : ¬ v 413 := u3x1 (d10450 v h) (neg2 b444) (neg2 b138)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b91 : ¬ v 91 := u3x1 h.g9.c768 (neg2 b138) b2
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b540 : ¬ v 540 := u3x0 h.g31.c2680 (neg2 b60) b2
  have b373 : ¬ v 373 := u3x0 h.g23.c2049 (neg2 b60) b2
  have b100 : ¬ v 100 := u5x0 (d10322 v h) b20 b208 b207 b206
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b34 : ¬ v 34 := u20x0 (d12797 v h) (neg2 b311) b414 b413 (neg2 b444) (neg2 b378) (neg2 b7) (neg2 b17) b614 (neg2 b341) b508 b509 (neg2 b6) b123 (neg2 b92) b373 (neg2 b36) (neg2 b18) (neg2 b102) (neg2 b60)
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b39 : v 39 := u5x0 (d10277 v h) (neg2 b311) b614 b612 (neg2 b102)
  have b13 : ¬ v 13 := u4x1 h.g1.c105 (neg2 b7) (neg2 b36) (neg2 b39)
  have b143 : ¬ v 143 := u2x0 h.g9.c790 b13
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b539 : ¬ v 539 := u2x1 (d11127 v h) b13
  have b542 : v 542 := u6x2 (d10131 v h) b13 (neg2 b311) b540 b539 (neg2 b84)
  have b144 : v 144 := u6x2 (d9808 v h) b78 (neg2 b57) b143 b2 b142
  have b5 : v 5 := u6x4 (d9832 v h) b79 (neg2 b57) b179 b177 b178
  have b9 : v 9 := u3x2 h.g31.c2699 (neg2 b542) (neg2 b347)
  have b99 : v 99 := u2x1 h.g9.c791 (neg2 b144)
  have b10 : ¬ v 10 := u4x3 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6)
  exact u5x5 (d10005 v h) (neg2 b99) b10 b243 b242 b241

theorem d12799 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ ¬ v 378 ∨ ¬ v 7 ∨ ¬ v 17 ∨ v 614 ∨ ¬ v 341 ∨ v 508 ∨ v 509 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b20 : ¬ v 20 := u6x0 (d12640 v h) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b578 : ¬ v 578 := u3x0 h.g35.c3077 (neg2 b341) b20
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b2 : ¬ v 2 := u7x1 (d12792 v h) (neg2 b36) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b138 : v 138 := u4x1 (d11432 v h) b2 (neg2 b84) b136
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b413 : ¬ v 413 := u3x1 (d10450 v h) (neg2 b444) (neg2 b138)
  have b414 : ¬ v 414 := u3x1 (d10453 v h) (neg2 b444) (neg2 b138)
  have b311 : ¬ v 311 := u14x0 (d12798 v h) (neg2 b444) (neg2 b378) (neg2 b7) (neg2 b17) b614 (neg2 b341) b508 b509 (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b576 : v 576 := u5x1 (d10199 v h) b311 b578 b575 (neg2 b93)
  have b411 : v 411 := u6x1 (d12763 v h) (neg2 b576) b413 (neg2 b444) b414 (neg2 b6)
  have b19 : v 19 := u3x2 h.g35.c3060 (neg2 b576) (neg2 b61)
  have b3 : v 3 := u2x1 (d8448 v h) (neg2 b411)
  exact u4x4 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17) (neg2 b19)

theorem d12800 (v : Nat → Prop) (h : Inputs v) : v 576 ∨ ¬ v 378 ∨ ¬ v 17 ∨ v 476 ∨ v 477 ∨ v 509 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b576 : ¬ v 576 := fun z => rejected (Or.inl z)
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b20 : ¬ v 20 := u6x0 (d12640 v h) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b2 : ¬ v 2 := u7x1 (d12792 v h) (neg2 b36) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b138 : v 138 := u4x1 (d11432 v h) b2 (neg2 b84) b136
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b508 : ¬ v 508 := u6x2 (d10511 v h) b476 b475 b208 b207 b206
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b614 : ¬ v 614 := u9x3 (d12646 v h) b475 b477 b476 b509 (neg2 b29) b207 b208 b206
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b373 : ¬ v 373 := u3x0 h.g23.c2049 (neg2 b60) b2
  have b540 : ¬ v 540 := u3x0 h.g31.c2680 (neg2 b60) b2
  have b7 : v 7 := u14x0 (d12794 v h) (neg2 b17) (neg2 b341) b476 b475 b540 b373 (neg2 b138) b2 b346 b20 (neg2 b93) b342 (neg2 b84)
  have b444 : ¬ v 444 := u13x0 (d12799 v h) (neg2 b378) (neg2 b7) (neg2 b17) b614 (neg2 b341) b508 b509 (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b445 : v 445 := u5x2 (d10346 v h) (neg2 b341) b20 b443 b444
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b389 : ¬ v 389 := u2x0 h.g23.c2088 (neg2 b287)
  have b414 : ¬ v 414 := u3x0 (d10449 v h) (neg2 b138) (neg2 b445)
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b578 : ¬ v 578 := u3x0 h.g35.c3077 (neg2 b341) b20
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b19 : v 19 := u8x6 (d6887 v h) (neg2 b378) (neg2 b93) b475 b444 b576 b476 b20
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b3 : ¬ v 3 := u4x0 h.g2.c170 (neg2 b6) (neg2 b17) (neg2 b19)
  have b405 : ¬ v 405 := u2x0 h.g24.c2132 (neg2 b311)
  have b23 : v 23 := u3x2 h.g26.c2314 (neg2 b445) (neg2 b311)
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b14 : ¬ v 14 := u4x1 h.g2.c185 (neg2 b6) (neg2 b19) (neg2 b23)
  have b157 : ¬ v 157 := u2x0 h.g9.c827 b85
  have b413 : ¬ v 413 := u3x0 h.g24.c2188 (neg2 b311) b14
  have b78 : ¬ v 78 := u3x0 (d8262 v h) b414 b413
  have b59 : ¬ v 59 := u4x0 (d10474 v h) b3 b414 b413
  have b65 : ¬ v 65 := u5x0 (d10420 v h) b14 b414 b413 b411
  have b323 : ¬ v 323 := u11x0 (d12751 v h) b85 b78 b477 (neg2 b17) b508 b476 b509 b154 b159 (neg2 b60)
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b406 : ¬ v 406 := u2x0 h.g24.c2134 b323
  have b13 : v 13 := u5x4 (d9724 v h) b59 (neg2 b381) b406 b405
  have b39 : ¬ v 39 := u4x3 h.g1.c105 (neg2 b7) (neg2 b13) (neg2 b36)
  have b5 : ¬ v 5 := u4x0 h.g0.c45 (neg2 b13) (neg2 b19) (neg2 b23)
  have b158 : ¬ v 158 := u2x0 h.g9.c832 b39
  have b377 : ¬ v 377 := u5x1 (d9716 v h) b59 b390 b5 b389
  have b34 : v 34 := u6x5 (d9820 v h) b78 (neg2 b75) b158 b159 b157
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b35 : ¬ v 35 := u4x3 h.g4.c344 (neg2 b18) (neg2 b19) (neg2 b34)
  exact u5x5 (d11437 v h) b35 (neg2 b61) (neg2 b102) b614 (neg2 b287)

theorem d12801 (v : Nat → Prop) (h : Inputs v) : v 612 ∨ v 375 ∨ v 33 ∨ ¬ v 34 ∨ ¬ v 287 ∨ v 444 ∨ v 575 ∨ v 443 ∨ ¬ v 7 ∨ v 614 ∨ v 476 ∨ v 475 ∨ v 373 ∨ ¬ v 36 ∨ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 := by
  apply Classical.byContradiction
  intro rejected
  have b612 : ¬ v 612 := fun z => rejected (Or.inl z)
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b35 : v 35 := u5x0 (d10273 v h) (neg2 b287) b614 b612 (neg2 b102)
  have b275 : ¬ v 275 := u5x0 (d10274 v h) b33 b614 b612 (neg2 b102)
  have b19 : ¬ v 19 := u4x1 h.g4.c344 (neg2 b18) (neg2 b34) (neg2 b35)
  have b5 : ¬ v 5 := u4x0 h.g1.c98 (neg2 b7) (neg2 b35) (neg2 b36)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b61 : ¬ v 61 := u9x1 (d6513 v h) b19 b444 b443 b575 b20 b475 (neg2 b93) b476
  have b377 : ¬ v 377 := u5x1 (d10304 v h) b5 b374 b375 b373
  exact u2x2 h.g26.c2275 b377 b61

theorem d12802 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 79 ∨ ¬ v 65 ∨ v 444 ∨ ¬ v 378 ∨ ¬ v 7 ∨ ¬ v 17 ∨ v 614 ∨ ¬ v 341 ∨ v 476 ∨ v 509 ∨ v 373 ∨ v 2 ∨ v 207 ∨ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 57 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b445 : v 445 := u5x2 (d10346 v h) (neg2 b341) b20 b443 b444
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b138 : v 138 := u4x1 (d11432 v h) b2 (neg2 b84) b136
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b508 : ¬ v 508 := u6x2 (d10511 v h) b476 b475 b208 b207 b206
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b100 : ¬ v 100 := u5x0 (d10322 v h) b20 b208 b207 b206
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b33 : ¬ v 33 := u4x2 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b34)
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b612 : v 612 := u18x0 (d12801 v h) b375 b33 (neg2 b34) (neg2 b287) b444 b575 b443 (neg2 b7) b614 b476 b475 b373 (neg2 b36) b20 (neg2 b93) (neg2 b18) (neg2 b102)
  have b39 : v 39 := u3x2 h.g39.c3443 (neg2 b612) (neg2 b65)
  have b13 : ¬ v 13 := u4x1 h.g1.c105 (neg2 b7) (neg2 b36) (neg2 b39)
  have b23 : ¬ v 23 := u4x1 h.g4.c348 (neg2 b18) (neg2 b34) (neg2 b39)
  have b143 : ¬ v 143 := u2x0 h.g9.c790 b13
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b311 : ¬ v 311 := u3x1 h.g26.c2314 (neg2 b445) b23
  have b5 : v 5 := u6x4 (d9832 v h) b79 (neg2 b57) b179 b177 b178
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b99 : ¬ v 99 := u5x3 (d11095 v h) b8 b207 (neg2 b92) b206
  have b571 : ¬ v 571 := u3x0 h.g34.c3011 (neg2 b378) b8
  have b574 : ¬ v 574 := u3x0 h.g34.c3036 (neg2 b341) b8
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b572 : v 572 := u5x2 (d10191 v h) b311 b574 b571 (neg2 b92)
  have b78 : v 78 := u6x0 (d9808 v h) (neg2 b57) b144 b143 b2 b142
  exact u2x2 h.g34.c3016 (neg2 b572) (neg2 b78)

theorem d12803 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ ¬ v 17 ∨ v 476 ∨ v 477 ∨ v 509 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b20 : ¬ v 20 := u6x0 (d12640 v h) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b2 : ¬ v 2 := u7x1 (d12792 v h) (neg2 b36) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b138 : v 138 := u4x1 (d11432 v h) b2 (neg2 b84) b136
  have b373 : ¬ v 373 := u3x0 h.g23.c2049 (neg2 b60) b2
  have b540 : ¬ v 540 := u3x0 h.g31.c2680 (neg2 b60) b2
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b7 : v 7 := u14x0 (d12794 v h) (neg2 b17) (neg2 b341) b476 b475 b540 b373 (neg2 b138) b2 b346 b20 (neg2 b93) b342 (neg2 b84)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b614 : ¬ v 614 := u9x3 (d12646 v h) b475 b477 b476 b509 (neg2 b29) b207 b208 b206
  have b508 : ¬ v 508 := u6x2 (d10511 v h) b476 b475 b208 b207 b206
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b444 : ¬ v 444 := u13x0 (d12799 v h) (neg2 b378) (neg2 b7) (neg2 b17) b614 (neg2 b341) b508 b509 (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b445 : v 445 := u5x2 (d10346 v h) (neg2 b341) b20 b443 b444
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b414 : ¬ v 414 := u3x0 (d10449 v h) (neg2 b138) (neg2 b445)
  have b576 : v 576 := u11x0 (d12800 v h) (neg2 b378) (neg2 b17) b476 b477 b509 (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b79 : ¬ v 79 := u2x1 h.g35.c3057 (neg2 b576)
  have b34 : ¬ v 34 := u20x0 (d12802 v h) b79 (neg2 b65) b444 (neg2 b378) (neg2 b7) (neg2 b17) b614 (neg2 b341) b476 b509 b373 b2 b207 b20 (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b57) (neg2 b69)
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b281 : ¬ v 281 := u5x0 (d10278 v h) b34 b614 b612 (neg2 b102)
  have b35 : v 35 := u5x0 (d10273 v h) (neg2 b287) b614 b612 (neg2 b102)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b8 : ¬ v 8 := u4x1 h.g2.c238 (neg2 b6) (neg2 b35) (neg2 b36)
  have b78 : ¬ v 78 := u3x0 (d8262 v h) b414 b413
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b571 : ¬ v 571 := u3x0 h.g34.c3011 (neg2 b378) b8
  have b574 : ¬ v 574 := u3x0 h.g34.c3036 (neg2 b341) b8
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b14 : v 14 := u5x1 (d10420 v h) (neg2 b65) b414 b413 b411
  have b157 : v 157 := u10x2 (d12319 v h) b78 (neg2 b7) b144 b2 b34 (neg2 b36) b159 (neg2 b60) b142
  have b39 : ¬ v 39 := u4x3 h.g2.c241 (neg2 b6) (neg2 b14) (neg2 b35)
  have b85 : v 85 := u2x1 h.g9.c827 (neg2 b157)
  have b311 : ¬ v 311 := u5x1 (d10277 v h) b39 b614 b612 (neg2 b102)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b572 : v 572 := u5x2 (d10191 v h) b311 b574 b571 (neg2 b92)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  exact u3x3 h.g34.c3018 (neg2 b572) (neg2 b60) b4

theorem d12804 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 476 ∨ v 477 ∨ v 509 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inl z))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b20 : ¬ v 20 := u6x0 (d12640 v h) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b2 : ¬ v 2 := u7x1 (d12792 v h) (neg2 b36) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b138 : v 138 := u4x1 (d11432 v h) b2 (neg2 b84) b136
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b333 : ¬ v 333 := u3x0 (d11516 v h) (neg2 b6) (neg2 b138)
  have b91 : ¬ v 91 := u3x1 h.g9.c768 (neg2 b138) b2
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b540 : ¬ v 540 := u3x0 h.g31.c2680 (neg2 b60) b2
  have b373 : ¬ v 373 := u3x0 h.g23.c2049 (neg2 b60) b2
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b100 : ¬ v 100 := u5x0 (d10322 v h) b20 b208 b207 b206
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b354 : ¬ v 354 := u2x0 h.g21.c1888 (neg2 b60)
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b331 : ¬ v 331 := u2x0 h.g19.c1722 (neg2 b60)
  have b330 : ¬ v 330 := u2x0 h.g19.c1708 (neg2 b60)
  have b77 : v 77 := u2x0 h.g18.c1653 (neg2 b60)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b7 : v 7 := u14x0 (d12794 v h) (neg2 b17) (neg2 b341) b476 b475 b540 b373 (neg2 b138) b2 b346 b20 (neg2 b93) b342 (neg2 b84)
  have b378 : ¬ v 378 := u10x0 (d12803 v h) (neg2 b17) b476 b477 b509 (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b78 : ¬ v 78 := u2x1 h.g27.c2403 b378
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b79 : ¬ v 79 := u2x1 h.g27.c2404 b378
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b355 : ¬ v 355 := u2x0 h.g21.c1901 b83
  have b86 : ¬ v 86 := u7x1 (d10087 v h) b20 b342 b343 (neg2 b341) b345 b346
  have b90 : v 90 := u6x0 (d10084 v h) b342 b343 (neg2 b341) b345 b346
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b167 : ¬ v 167 := u2x0 h.g10.c856 (neg2 b90)
  have b49 : v 49 := u3x2 h.g7.c628 (neg2 b69) (neg2 b90)
  have b8 : ¬ v 8 := u11x2 (d12697 v h) b79 (neg2 b7) b192 b184 b179 b182 (neg2 b36) b194 (neg2 b60) b177
  have b50 : ¬ v 50 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b49)
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b572 : ¬ v 572 := u3x0 h.g34.c3020 (neg2 b62) b8
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b574 : ¬ v 574 := u3x0 h.g34.c3036 (neg2 b341) b8
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b169 : ¬ v 169 := u2x0 h.g10.c861 b99
  have b34 : v 34 := u19x4 (d12771 v h) b476 b477 b426 b414 (neg2 b7) (neg2 b62) b509 b475 (neg2 b6) (neg2 b29) b207 (neg2 b92) (neg2 b36) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b143 : v 143 := u6x3 (d9808 v h) b78 (neg2 b57) b144 b2 b142
  have b168 : v 168 := u6x2 (d9828 v h) b78 (neg2 b77) b169 b167 b50
  have b33 : ¬ v 33 := u4x2 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b34)
  have b13 : v 13 := u2x1 h.g9.c790 (neg2 b143)
  have b55 : v 55 := u2x1 h.g10.c860 (neg2 b168)
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b39 : ¬ v 39 := u4x3 h.g1.c105 (neg2 b7) (neg2 b13) (neg2 b36)
  have b52 : ¬ v 52 := u4x2 h.g1.c161 (neg2 b7) (neg2 b13) (neg2 b55)
  have b1 : ¬ v 1 := u4x0 h.g1.c146 (neg2 b13) (neg2 b49) (neg2 b55)
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b193 : ¬ v 193 := u2x0 h.g11.c970 b39
  have b104 : ¬ v 104 := u5x1 (d10315 v h) b52 b208 b207 b206
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b22 : ¬ v 22 := u4x1 h.g4.c347 (neg2 b18) (neg2 b34) (neg2 b38)
  have b35 : v 35 := u6x4 (d9844 v h) b79 (neg2 b75) b193 b194 b192
  have b358 : ¬ v 358 := u2x0 h.g21.c1924 b104
  have b334 : ¬ v 334 := u2x0 h.g19.c1743 b104
  have b4 : ¬ v 4 := u4x0 h.g2.c232 (neg2 b6) (neg2 b34) (neg2 b35)
  have b12 : ¬ v 12 := u4x1 h.g2.c240 (neg2 b6) (neg2 b35) (neg2 b38)
  have b353 : ¬ v 353 := u6x4 (d10100 v h) b22 (neg2 b93) b354 b355 b358
  have b329 : ¬ v 329 := u7x4 (d10073 v h) (neg2 b84) b2 b334 b331 b333 b330
  have b542 : ¬ v 542 := u2x0 h.g31.c2694 b353
  have b434 : ¬ v 434 := u2x0 h.g25.c2249 b329
  have b305 : v 305 := u5x0 (d10127 v h) b542 b540 b539 (neg2 b84)
  exact u7x7 (d11364 v h) (neg2 b305) b574 b572 b4 b12 b434 (neg2 b92)

theorem d12805 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 17 ∨ ¬ v 341 ∨ v 540 ∨ v 373 ∨ ¬ v 138 ∨ v 2 ∨ v 346 ∨ v 20 ∨ ¬ v 93 ∨ v 342 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b346 : ¬ v 346 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b578 : ¬ v 578 := u3x0 h.g35.c3077 (neg2 b341) b20
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b375 : ¬ v 375 := u3x0 h.g23.c2067 (neg2 b341) b7
  have b542 : ¬ v 542 := u3x0 h.g31.c2698 (neg2 b341) b7
  have b343 : v 343 := u7x3 (d10086 v h) b7 (neg2 b84) b342 (neg2 b341) b345 b346
  have b83 : v 83 := u2x1 h.g20.c1811 (neg2 b343)
  have b539 : ¬ v 539 := u2x0 h.g30.c2669 (neg2 b83)
  have b411 : ¬ v 411 := u2x0 h.g24.c2165 (neg2 b83)
  have b374 : v 374 := u4x1 (d10301 v h) (neg2 b83) b375 b373
  have b281 : ¬ v 281 := u6x0 (d10130 v h) b2 b542 b540 b539 (neg2 b84)
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b445 : ¬ v 445 := u3x0 h.g26.c2309 (neg2 b275) b17
  have b576 : v 576 := u5x2 (d10482 v h) (neg2 b275) b17 b578 (neg2 b93)
  have b444 : v 444 := u5x4 (d10346 v h) (neg2 b341) b20 b445 b443
  have b414 : ¬ v 414 := u3x1 (d10453 v h) (neg2 b444) (neg2 b138)
  exact u6x6 (d12763 v h) (neg2 b576) b411 b413 (neg2 b444) b414 (neg2 b6)

theorem d12806 (v : Nat → Prop) (h : Inputs v) : v 375 ∨ ¬ v 380 ∨ v 316 ∨ v 374 ∨ ¬ v 311 ∨ ¬ v 7 ∨ ¬ v 341 ∨ v 123 ∨ v 373 ∨ v 346 ∨ ¬ v 36 ∨ v 345 ∨ v 124 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b375 : ¬ v 375 := fun z => rejected (Or.inl z)
  have b380 : v 380 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b316 : ¬ v 316 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b311 : v 311 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b346 : ¬ v 346 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b312 : ¬ v 312 := u2x0 h.g17.c1562 (neg2 b60)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b82 : ¬ v 82 := u4x0 (d10296 v h) b374 b375 b373
  have b83 : ¬ v 83 := u4x0 (d10301 v h) b374 b375 b373
  have b58 : ¬ v 58 := u3x0 (d9261 v h) b375 b374
  have b11 : v 11 := u5x0 (d10303 v h) (neg2 b380) b374 b375 b373
  have b313 : ¬ v 313 := u2x0 h.g18.c1575 b82
  have b343 : ¬ v 343 := u2x0 h.g20.c1811 b83
  have b38 : ¬ v 38 := u4x3 h.g1.c104 (neg2 b7) (neg2 b11) (neg2 b36)
  have b89 : v 89 := u5x0 (d10049 v h) b316 b312 b313 (neg2 b311)
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  have b41 : v 41 := u3x2 h.g7.c627 (neg2 b69) (neg2 b89)
  have b44 : v 44 := u7x0 (d10089 v h) (neg2 b89) b342 b343 (neg2 b341) b345 b346
  have b33 : v 33 := u6x3 (d9796 v h) b58 (neg2 b75) b124 b123 b122
  exact u4x4 h.g6.c507 (neg2 b33) (neg2 b36) (neg2 b41) (neg2 b44)

theorem d12807 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ ¬ v 378 ∨ ¬ v 7 ∨ v 17 ∨ v 578 ∨ v 476 ∨ v 477 ∨ v 509 ∨ v 189 ∨ v 184 ∨ v 179 ∨ v 2 ∨ v 207 ∨ v 208 ∨ v 345 ∨ ¬ v 93 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b184 : ¬ v 184 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b138 : v 138 := u4x1 (d11432 v h) b2 (neg2 b84) b136
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b508 : ¬ v 508 := u6x2 (d10511 v h) b476 b475 b208 b207 b206
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b614 : ¬ v 614 := u9x3 (d12646 v h) b475 b477 b476 b509 (neg2 b29) b207 b208 b206
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b91 : ¬ v 91 := u3x1 h.g9.c768 (neg2 b138) b2
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b373 : ¬ v 373 := u3x0 h.g23.c2049 (neg2 b60) b2
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b413 : ¬ v 413 := u3x1 (d10450 v h) (neg2 b444) (neg2 b138)
  have b78 : ¬ v 78 := u3x1 (d12157 v h) (neg2 b138) (neg2 b444)
  have b414 : ¬ v 414 := u3x1 (d10453 v h) (neg2 b444) (neg2 b138)
  have b8 : ¬ v 8 := u11x2 (d12697 v h) b79 (neg2 b7) b192 b184 b179 b182 (neg2 b36) b194 (neg2 b60) b177
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b576 : ¬ v 576 := u6x0 (d12763 v h) b411 b413 (neg2 b444) b414 (neg2 b6)
  have b143 : v 143 := u6x3 (d9808 v h) b78 (neg2 b57) b144 b2 b142
  have b275 : ¬ v 275 := u5x0 (d10482 v h) b17 b576 b578 (neg2 b93)
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b13 : v 13 := u2x1 h.g9.c790 (neg2 b143)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b39 : ¬ v 39 := u4x3 h.g1.c105 (neg2 b7) (neg2 b13) (neg2 b36)
  have b193 : ¬ v 193 := u2x0 h.g11.c970 b39
  have b316 : ¬ v 316 := u3x0 h.g18.c1603 (neg2 b102) b39
  have b612 : v 612 := u5x3 (d10277 v h) b39 (neg2 b311) b614 (neg2 b102)
  have b35 : v 35 := u6x4 (d9844 v h) b79 (neg2 b75) b193 b194 b192
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b24 : v 24 := u3x2 h.g26.c2307 (neg2 b444) (neg2 b66)
  have b16 : v 16 := u5x1 (d10421 v h) (neg2 b66) b414 b413 b411
  have b64 : ¬ v 64 := u7x0 (d12790 v h) (neg2 b16) (neg2 b24) b411 (neg2 b444) b414 b413
  have b380 : v 380 := u2x0 h.g30.c2653 b64
  have b375 : v 375 := u15x0 (d12806 v h) (neg2 b380) b316 b374 (neg2 b311) (neg2 b7) (neg2 b341) b123 b373 b346 (neg2 b36) b345 b124 (neg2 b60) (neg2 b69)
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b9 : v 9 := u3x2 h.g23.c2068 (neg2 b375) (neg2 b347)
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b33 : v 33 := u4x1 (d10463 v h) (neg2 b323) b509 b508
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b27 : ¬ v 27 := u4x1 h.g5.c422 (neg2 b25) (neg2 b33) (neg2 b35)
  have b188 : ¬ v 188 := u2x0 h.g11.c956 b31
  exact u6x6 (d9841 v h) b79 (neg2 b74) b189 b188 b187 b27

theorem d12808 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 311 ∨ ¬ v 19 ∨ ¬ v 445 ∨ ¬ v 378 ∨ ¬ v 7 ∨ v 192 ∨ v 17 ∨ v 458 ∨ v 614 ∨ v 508 ∨ v 509 ∨ v 507 ∨ v 540 ∨ v 373 ∨ v 20 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 75 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b311 : v 311 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b458 : ¬ v 458 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b23 : v 23 := u3x2 h.g26.c2314 (neg2 b445) (neg2 b311)
  have b275 : ¬ v 275 := u3x1 h.g26.c2309 (neg2 b445) b17
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b35 : ¬ v 35 := u4x3 h.g4.c344 (neg2 b18) (neg2 b19) (neg2 b34)
  have b39 : ¬ v 39 := u4x3 h.g4.c348 (neg2 b18) (neg2 b23) (neg2 b34)
  have b335 : ¬ v 335 := u5x1 (d10121 v h) b35 b509 b508 b507
  have b61 : ¬ v 61 := u5x1 (d11437 v h) b35 (neg2 b102) b614 (neg2 b287)
  have b193 : ¬ v 193 := u2x0 h.g11.c970 b39
  have b450 : ¬ v 450 := u2x0 h.g26.c2331 b335
  have b457 : v 457 := u5x3 (d9932 v h) b61 (neg2 b378) b20 b458
  have b79 : v 79 := u6x0 (d9844 v h) (neg2 b75) b193 b194 b35 b192
  have b449 : v 449 := u4x1 (d9742 v h) b61 b450 b17
  have b44 : v 44 := u2x1 h.g27.c2352 (neg2 b457)
  have b539 : ¬ v 539 := u2x0 h.g30.c2665 (neg2 b79)
  have b375 : v 375 := u4x2 (d10299 v h) (neg2 b79) b374 b373
  have b41 : v 41 := u2x1 h.g26.c2330 (neg2 b449)
  have b1 : ¬ v 1 := u4x0 h.g1.c115 (neg2 b7) (neg2 b41) (neg2 b44)
  have b542 : v 542 := u7x4 (d11388 v h) (neg2 b311) (neg2 b445) b539 b540 (neg2 b84) (neg2 b19)
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  exact u3x3 h.g31.c2695 (neg2 b542) (neg2 b323) b1

theorem d12809 (v : Nat → Prop) (h : Inputs v) : v 576 ∨ ¬ v 445 ∨ v 444 ∨ ¬ v 378 ∨ ¬ v 7 ∨ v 192 ∨ v 17 ∨ v 578 ∨ v 458 ∨ v 614 ∨ v 508 ∨ v 476 ∨ v 509 ∨ v 475 ∨ v 507 ∨ v 540 ∨ v 373 ∨ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b576 : ¬ v 576 := fun z => rejected (Or.inl z)
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b458 : ¬ v 458 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b19 : v 19 := u8x6 (d6887 v h) (neg2 b378) (neg2 b93) b475 b444 b576 b476 b20
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b23 : v 23 := u3x2 h.g26.c2314 (neg2 b445) (neg2 b311)
  have b34 : ¬ v 34 := u20x0 (d12808 v h) (neg2 b311) (neg2 b19) (neg2 b445) (neg2 b378) (neg2 b7) b192 b17 b458 b614 b508 b509 b507 b540 b373 b20 (neg2 b18) (neg2 b102) (neg2 b75) (neg2 b84)
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b35 : v 35 := u5x0 (d10273 v h) (neg2 b287) b614 b612 (neg2 b102)
  have b39 : v 39 := u5x0 (d10277 v h) (neg2 b311) b614 b612 (neg2 b102)
  exact u4x4 h.g4.c353 (neg2 b19) (neg2 b23) (neg2 b35) (neg2 b39)

theorem d12810 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ ¬ v 34 ∨ v 574 ∨ v 571 ∨ v 79 ∨ ¬ v 65 ∨ v 192 ∨ v 614 ∨ ¬ v 138 ∨ ¬ v 102 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b574 : ¬ v 574 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b571 : ¬ v 571 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b193 : ¬ v 193 := u2x0 h.g11.c970 b39
  have b612 : ¬ v 612 := u3x0 h.g39.c3443 (neg2 b65) b39
  have b35 : v 35 := u6x4 (d9844 v h) b79 (neg2 b75) b193 b194 b192
  have b311 : ¬ v 311 := u5x1 (d10277 v h) b39 b614 b612 (neg2 b102)
  have b4 : ¬ v 4 := u4x0 h.g2.c232 (neg2 b6) (neg2 b34) (neg2 b35)
  have b572 : v 572 := u5x2 (d10191 v h) b311 b574 b571 (neg2 b92)
  exact u3x3 h.g34.c3018 (neg2 b572) (neg2 b60) b4

theorem d12811 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 144 ∨ v 574 ∨ v 571 ∨ v 79 ∨ ¬ v 65 ∨ ¬ v 445 ∨ ¬ v 7 ∨ v 192 ∨ v 614 ∨ ¬ v 138 ∨ v 2 ∨ ¬ v 36 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ v 142 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b144 : ¬ v 144 := fun z => rejected (Or.inr (Or.inl z))
  have b574 : ¬ v 574 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b571 : ¬ v 571 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b142 : ¬ v 142 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b39 : v 39 := u11x0 (d12810 v h) (neg2 b34) b574 b571 b79 (neg2 b65) b192 b614 (neg2 b138) (neg2 b102) (neg2 b60)
  have b13 : ¬ v 13 := u4x1 h.g1.c105 (neg2 b7) (neg2 b36) (neg2 b39)
  have b23 : ¬ v 23 := u4x1 h.g4.c348 (neg2 b18) (neg2 b34) (neg2 b39)
  have b143 : ¬ v 143 := u2x0 h.g9.c790 b13
  have b311 : ¬ v 311 := u3x1 h.g26.c2314 (neg2 b445) b23
  have b78 : v 78 := u6x0 (d9808 v h) (neg2 b57) b144 b143 b2 b142
  have b572 : v 572 := u5x2 (d10191 v h) b311 b574 b571 (neg2 b92)
  exact u2x2 h.g34.c3016 (neg2 b572) (neg2 b78)

theorem d12812 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ v 476 ∨ v 477 ∨ v 509 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inl z))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b20 : ¬ v 20 := u6x0 (d12640 v h) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b2 : ¬ v 2 := u7x1 (d12792 v h) (neg2 b36) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b138 : v 138 := u4x1 (d11432 v h) b2 (neg2 b84) b136
  have b373 : ¬ v 373 := u3x0 h.g23.c2049 (neg2 b60) b2
  have b540 : ¬ v 540 := u3x0 h.g31.c2680 (neg2 b60) b2
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b17 : ¬ v 17 := u9x0 (d12804 v h) b476 b477 b509 (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b7 : v 7 := u12x0 (d12805 v h) b17 (neg2 b341) b540 b373 (neg2 b138) b2 b346 b20 (neg2 b93) b342 (neg2 b84)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b578 : ¬ v 578 := u3x0 h.g35.c3077 (neg2 b341) b20
  have b458 : ¬ v 458 := u2x0 h.g27.c2354 (neg2 b341)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b614 : ¬ v 614 := u9x3 (d12646 v h) b475 b477 b476 b509 (neg2 b29) b207 b208 b206
  have b508 : ¬ v 508 := u6x2 (d10511 v h) b476 b475 b208 b207 b206
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b100 : ¬ v 100 := u5x0 (d10322 v h) b20 b208 b207 b206
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b444 : ¬ v 444 := u19x0 (d12807 v h) (neg2 b378) (neg2 b7) b17 b578 b476 b477 b509 b189 b184 b179 b2 b207 b208 b345 (neg2 b93) (neg2 b102) (neg2 b60) (neg2 b69)
  have b445 : v 445 := u5x2 (d10346 v h) (neg2 b341) b20 b443 b444
  have b275 : ¬ v 275 := u3x1 h.g26.c2309 (neg2 b445) b17
  have b414 : ¬ v 414 := u3x0 (d10449 v h) (neg2 b138) (neg2 b445)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b576 : v 576 := u23x0 (d12809 v h) (neg2 b445) b444 (neg2 b378) (neg2 b7) b192 b17 b578 b458 b614 b508 b476 b509 b475 b507 b540 b373 b20 (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b84)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b79 : ¬ v 79 := u2x1 h.g35.c3057 (neg2 b576)
  have b8 : ¬ v 8 := u11x2 (d12697 v h) b79 (neg2 b7) b192 b184 b179 b182 (neg2 b36) b194 (neg2 b60) b177
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b571 : ¬ v 571 := u3x0 h.g34.c3011 (neg2 b378) b8
  have b574 : ¬ v 574 := u3x0 h.g34.c3036 (neg2 b341) b8
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b34 : ¬ v 34 := u17x0 (d12811 v h) b144 b574 b571 b79 (neg2 b65) (neg2 b445) (neg2 b7) b192 b614 (neg2 b138) b2 (neg2 b36) (neg2 b18) (neg2 b102) (neg2 b60) b142
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b281 : ¬ v 281 := u5x0 (d10278 v h) b34 b614 b612 (neg2 b102)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b78 : ¬ v 78 := u3x0 (d8262 v h) b414 b413
  have b157 : v 157 := u10x2 (d12319 v h) b78 (neg2 b7) b144 b2 b34 (neg2 b36) b159 (neg2 b60) b142
  have b85 : v 85 := u2x1 h.g9.c827 (neg2 b157)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b343 : v 343 := u7x3 (d10088 v h) b8 (neg2 b85) b342 (neg2 b341) b345 b346
  have b323 : ¬ v 323 := u12x0 (d12758 v h) (neg2 b3) b79 b477 b86 b508 b476 b509 b189 (neg2 b6) b194 (neg2 b60)
  have b83 : v 83 := u2x1 h.g20.c1811 (neg2 b343)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  exact u4x4 (d10301 v h) (neg2 b83) b374 b375 b373

theorem d12813 (v : Nat → Prop) (h : Inputs v) : v 476 ∨ v 477 ∨ v 509 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b476 : ¬ v 476 := fun z => rejected (Or.inl z)
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inl z))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b20 : ¬ v 20 := u6x0 (d12640 v h) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b2 : ¬ v 2 := u7x1 (d12792 v h) (neg2 b36) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b138 : v 138 := u4x1 (d11432 v h) b2 (neg2 b84) b136
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b540 : ¬ v 540 := u3x0 h.g31.c2680 (neg2 b60) b2
  have b373 : ¬ v 373 := u3x0 h.g23.c2049 (neg2 b60) b2
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b100 : ¬ v 100 := u5x0 (d10322 v h) b20 b208 b207 b206
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b578 : ¬ v 578 := u3x0 h.g35.c3077 (neg2 b341) b20
  have b17 : ¬ v 17 := u9x0 (d12804 v h) b476 b477 b509 (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b7 : v 7 := u12x0 (d12805 v h) b17 (neg2 b341) b540 b373 (neg2 b138) b2 b346 b20 (neg2 b93) b342 (neg2 b84)
  have b378 : ¬ v 378 := u9x0 (d12812 v h) b476 b477 b509 (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b79 : ¬ v 79 := u2x1 h.g27.c2404 b378
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b19 : v 19 := u8x5 (d9531 v h) b20 (neg2 b93) b575 b476 b475 (neg2 b62) b443
  have b8 : ¬ v 8 := u11x2 (d12697 v h) b79 (neg2 b7) b192 b184 b179 b182 (neg2 b36) b194 (neg2 b60) b177
  have b445 : v 445 := u5x2 (d10346 v h) (neg2 b341) b20 b443 b444
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b23 : v 23 := u3x2 h.g26.c2314 (neg2 b445) (neg2 b311)
  have b34 : v 34 := u19x4 (d12771 v h) b476 b477 b426 b414 (neg2 b7) (neg2 b62) b509 b475 (neg2 b6) (neg2 b29) b207 (neg2 b92) (neg2 b36) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b39 : ¬ v 39 := u4x3 h.g4.c348 (neg2 b18) (neg2 b23) (neg2 b34)
  have b35 : ¬ v 35 := u4x3 h.g4.c344 (neg2 b18) (neg2 b19) (neg2 b34)
  have b193 : ¬ v 193 := u2x0 h.g11.c970 b39
  exact u6x6 (d9844 v h) b79 (neg2 b75) b193 b194 b35 b192

theorem d12814 (v : Nat → Prop) (h : Inputs v) : ¬ v 614 ∨ v 33 ∨ ¬ v 34 ∨ ¬ v 378 ∨ v 7 ∨ v 32 ∨ ¬ v 24 ∨ v 280 ∨ v 25 ∨ ¬ v 17 ∨ ¬ v 476 ∨ ¬ v 138 ∨ v 2 ∨ ¬ v 36 ∨ ¬ v 60 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b28 : ¬ v 28 := u4x1 h.g5.c429 (neg2 b26) (neg2 b34) (neg2 b36)
  have b580 : ¬ v 580 := u3x0 h.g35.c3102 (neg2 b62) b28
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b373 : ¬ v 373 := u3x0 h.g23.c2049 (neg2 b60) b2
  have b276 : ¬ v 276 := u2x0 h.g14.c1291 (neg2 b60)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b323 : ¬ v 323 := u3x1 h.g39.c3453 (neg2 b614) b33
  have b582 : ¬ v 582 := u3x0 h.g35.c3121 (neg2 b365) b32
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b374 : v 374 := u5x2 (d10305 v h) b7 (neg2 b378) b375 b373
  have b393 : v 393 := u5x2 (d9719 v h) (neg2 b62) (neg2 b378) b394 b7
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b44 : v 44 := u2x1 h.g23.c2100 (neg2 b393)
  have b94 : ¬ v 94 := u5x3 (d10483 v h) b25 (neg2 b275) b582 b580
  have b42 : ¬ v 42 := u4x2 h.g6.c513 (neg2 b34) (neg2 b36) (neg2 b44)
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b385 : ¬ v 385 := u2x0 h.g23.c2078 b42
  have b96 : ¬ v 96 := u3x1 h.g9.c772 (neg2 b138) b42
  have b214 : v 214 := u6x5 (d9856 v h) b80 (neg2 b57) b7 b213 b212
  have b376 : ¬ v 376 := u5x1 (d9715 v h) (neg2 b60) b385 b386 b2
  have b279 : ¬ v 279 := u2x0 h.g15.c1319 b96
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b82 : ¬ v 82 := u2x1 h.g24.c2155 b376
  have b1 : ¬ v 1 := u4x0 h.g0.c35 (neg2 b15) (neg2 b17) (neg2 b24)
  have b277 : ¬ v 277 := u2x0 h.g15.c1304 b82
  exact u7x7 (d10008 v h) (neg2 b84) b1 b280 b277 b276 b279 (neg2 b275)

theorem d12815 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 378 ∨ v 7 ∨ ¬ v 24 ∨ v 280 ∨ v 328 ∨ ¬ v 17 ∨ ¬ v 476 ∨ ¬ v 138 ∨ v 2 ∨ ¬ v 36 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b32 : ¬ v 32 := u4x3 h.g3.c321 (neg2 b18) (neg2 b24) (neg2 b26)
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b25 : ¬ v 25 := u4x2 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b26)
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b579 : ¬ v 579 := u2x0 (d8417 v h) b25
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b373 : ¬ v 373 := u3x0 h.g23.c2049 (neg2 b60) b2
  have b324 : ¬ v 324 := u2x0 h.g18.c1663 (neg2 b60)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b33 : ¬ v 33 := u4x2 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b34)
  have b28 : ¬ v 28 := u4x1 h.g5.c429 (neg2 b26) (neg2 b34) (neg2 b36)
  have b580 : ¬ v 580 := u3x0 h.g35.c3102 (neg2 b62) b28
  have b614 : ¬ v 614 := u16x0 (d12814 v h) b33 (neg2 b34) (neg2 b378) b7 b32 (neg2 b24) b280 b25 (neg2 b17) (neg2 b476) (neg2 b138) b2 (neg2 b36) (neg2 b60) (neg2 b84)
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b275 : ¬ v 275 := u5x0 (d10274 v h) b33 b614 b612 (neg2 b102)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b375 : v 375 := u5x3 (d10305 v h) b7 (neg2 b378) b374 b373
  have b394 : v 394 := u5x3 (d9718 v h) b59 (neg2 b378) b393 b7
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b52 : v 52 := u2x1 h.g23.c2103 (neg2 b394)
  have b582 : ¬ v 582 := u3x0 h.g35.c3115 (neg2 b323) b25
  have b50 : ¬ v 50 := u4x2 h.g6.c541 (neg2 b34) (neg2 b36) (neg2 b52)
  have b94 : ¬ v 94 := u6x4 (d10210 v h) b32 (neg2 b317) b582 b579 b580
  have b386 : ¬ v 386 := u2x0 h.g23.c2081 b50
  have b97 : ¬ v 97 := u3x1 h.g9.c773 (neg2 b138) b50
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b376 : ¬ v 376 := u5x1 (d9715 v h) (neg2 b60) b385 b386 b2
  have b327 : ¬ v 327 := u2x0 h.g19.c1691 b97
  have b214 : v 214 := u6x5 (d9856 v h) b80 (neg2 b57) b7 b213 b212
  have b83 : ¬ v 83 := u2x1 h.g24.c2156 b376
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b325 : ¬ v 325 := u2x0 h.g19.c1676 b83
  have b1 : ¬ v 1 := u4x0 h.g0.c35 (neg2 b15) (neg2 b17) (neg2 b24)
  exact u7x7 (d10064 v h) (neg2 b84) b1 b328 b325 b324 b327 (neg2 b323)

theorem d12816 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ v 7 ∨ ¬ v 24 ∨ v 280 ∨ v 328 ∨ ¬ v 17 ∨ v 21 ∨ ¬ v 476 ∨ v 509 ∨ v 507 ∨ ¬ v 138 ∨ v 2 ∨ ¬ v 36 ∨ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b32 : ¬ v 32 := u4x3 h.g3.c321 (neg2 b18) (neg2 b24) (neg2 b26)
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b285 : ¬ v 285 := u3x0 (d12426 v h) (neg2 b138) (neg2 b173)
  have b540 : ¬ v 540 := u3x0 h.g31.c2680 (neg2 b60) b2
  have b283 : ¬ v 283 := u2x0 h.g15.c1350 (neg2 b60)
  have b282 : ¬ v 282 := u2x0 h.g15.c1336 (neg2 b60)
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b539 : ¬ v 539 := u3x0 h.g30.c2673 (neg2 b378) b7
  have b34 : ¬ v 34 := u15x0 (d12815 v h) (neg2 b378) b7 (neg2 b24) b280 b328 (neg2 b17) (neg2 b476) (neg2 b138) b2 (neg2 b36) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b84)
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b281 : ¬ v 281 := u7x2 (d10017 v h) (neg2 b84) b2 b286 b283 b282 b285
  have b426 : ¬ v 426 := u2x0 h.g25.c2227 b329
  have b578 : ¬ v 578 := u3x0 h.g35.c3078 (neg2 b347) b21
  have b445 : v 445 := u5x2 (d10345 v h) b21 (neg2 b347) b443 b444
  have b425 : ¬ v 425 := u2x0 h.g25.c2224 b281
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b8 : v 8 := u5x2 (d9909 v h) (neg2 b62) (neg2 b378) b426 b425
  have b19 : v 19 := u6x0 (d10203 v h) (neg2 b287) b576 b578 b575 (neg2 b93)
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b542 : v 542 := u7x4 (d11388 v h) (neg2 b311) (neg2 b445) b539 b540 (neg2 b84) (neg2 b19)
  have b614 : v 614 := u5x2 (d10273 v h) b35 (neg2 b287) b612 (neg2 b102)
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b37 : v 37 := u3x2 h.g39.c3457 (neg2 b614) (neg2 b347)
  have b40 : v 40 := u5x0 (d10123 v h) (neg2 b365) b509 b508 b507
  exact u5x5 (d12478 v h) (neg2 b542) (neg2 b37) (neg2 b40) (neg2 b347) (neg2 b365)

theorem d12817 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 30 ∨ v 58 ∨ ¬ v 17 ∨ ¬ v 26 ∨ v 123 ∨ ¬ v 18 ∨ v 124 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b33 : ¬ v 33 := u4x2 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b34)
  have b38 : ¬ v 38 := u4x3 h.g5.c431 (neg2 b26) (neg2 b30) (neg2 b34)
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  exact u2x2 h.g8.c691 (neg2 b122) b38

theorem d12818 (v : Nat → Prop) (h : Inputs v) : ¬ v 614 ∨ v 508 ∨ ¬ v 30 ∨ v 58 ∨ ¬ v 24 ∨ ¬ v 17 ∨ v 509 ∨ v 507 ∨ v 123 ∨ ¬ v 29 ∨ v 124 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b37 : v 37 := u3x2 h.g39.c3457 (neg2 b614) (neg2 b347)
  have b40 : v 40 := u5x0 (d10123 v h) (neg2 b365) b509 b508 b507
  have b38 : ¬ v 38 := u4x3 h.g5.c443 (neg2 b29) (neg2 b30) (neg2 b37)
  have b33 : ¬ v 33 := u4x2 h.g4.c343 (neg2 b17) (neg2 b24) (neg2 b40)
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  exact u6x6 (d9796 v h) b58 (neg2 b75) b124 b33 b123 b122

theorem d12819 (v : Nat → Prop) (h : Inputs v) : ¬ v 411 ∨ ¬ v 382 ∨ ¬ v 24 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b411 : v 411 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b3 : v 3 := u2x1 (d8448 v h) (neg2 b411)
  have b16 : v 16 := u3x2 h.g24.c2172 (neg2 b411) (neg2 b382)
  exact u4x4 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b17) (neg2 b24)

theorem d12820 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 443 ∨ v 411 ∨ v 612 ∨ ¬ v 24 ∨ ¬ v 17 ∨ v 444 ∨ ¬ v 26 ∨ ¬ v 62 ∨ v 509 ∨ v 507 ∨ ¬ v 6 ∨ v 123 ∨ v 118 ∨ v 285 ∨ ¬ v 29 ∨ v 119 ∨ v 2 ∨ ¬ v 36 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : ¬ v 58 := fun z => rejected (Or.inl z)
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inl z))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b285 : ¬ v 285 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))
  have b25 : ¬ v 25 := u4x2 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b26)
  have b21 : ¬ v 21 := u4x1 h.g3.c318 (neg2 b18) (neg2 b26) (neg2 b29)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b283 : ¬ v 283 := u2x0 h.g15.c1350 (neg2 b60)
  have b282 : ¬ v 282 := u2x0 h.g15.c1336 (neg2 b60)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b117 : v 117 := u6x3 (d9793 v h) b58 (neg2 b74) b119 b25 b118
  have b30 : v 30 := u2x1 h.g7.c677 (neg2 b117)
  have b34 : ¬ v 34 := u9x0 (d12817 v h) (neg2 b30) b58 (neg2 b17) (neg2 b26) b123 (neg2 b18) b124 (neg2 b75)
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b281 : ¬ v 281 := u7x2 (d10017 v h) (neg2 b84) b2 b286 b283 b282 b285
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b614 : ¬ v 614 := u12x0 (d12818 v h) b508 (neg2 b30) b58 (neg2 b24) (neg2 b17) b509 b507 b123 (neg2 b29) b124 (neg2 b75)
  have b8 : v 8 := u5x1 (d10422 v h) (neg2 b62) b414 b413 b411
  have b445 : v 445 := u5x2 (d10345 v h) b21 (neg2 b347) b443 b444
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  exact u5x5 (d10273 v h) b35 (neg2 b287) b614 b612 (neg2 b102)

theorem d12821 (v : Nat → Prop) (h : Inputs v) : ¬ v 614 ∨ v 267 ∨ v 40 ∨ v 37 ∨ v 33 ∨ ¬ v 376 ∨ ¬ v 24 ∨ ¬ v 26 ∨ v 509 ∨ v 507 ∨ ¬ v 29 ∨ v 2 ∨ ¬ v 18 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b267 : ¬ v 267 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b373 : ¬ v 373 := u3x0 h.g23.c2049 (neg2 b60) b2
  have b76 : v 76 := u2x0 h.g14.c1281 (neg2 b60)
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b323 : ¬ v 323 := u3x1 h.g39.c3453 (neg2 b614) b33
  have b508 : v 508 := u5x3 (d10123 v h) b40 (neg2 b365) b509 b507
  have b586 : ¬ v 586 := u3x0 h.g36.c3162 (neg2 b365) b40
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b374 : v 374 := u5x2 (d10307 v h) (neg2 b376) b2 b375 b373
  have b385 : v 385 := u5x2 (d9715 v h) (neg2 b60) (neg2 b376) b386 b2
  have b584 : ¬ v 584 := u3x0 h.g36.c3144 (neg2 b63) b37
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b42 : v 42 := u2x1 h.g23.c2078 (neg2 b385)
  have b95 : ¬ v 95 := u5x3 (d10484 v h) (neg2 b275) b33 b586 b584
  have b45 : ¬ v 45 := u4x3 h.g5.c458 (neg2 b26) (neg2 b29) (neg2 b42)
  have b48 : ¬ v 48 := u4x3 h.g4.c377 (neg2 b18) (neg2 b24) (neg2 b42)
  have b268 : ¬ v 268 := u2x0 h.g14.c1258 b95
  have b269 : v 269 := u6x5 (d9896 v h) b81 (neg2 b76) b268 b267 b45
  exact u2x2 h.g14.c1263 (neg2 b269) b48

theorem d12822 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 17 ∨ ¬ v 476 ∨ v 509 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b20 : ¬ v 20 := u6x0 (d12640 v h) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b2 : ¬ v 2 := u7x1 (d12792 v h) (neg2 b36) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b138 : v 138 := u4x1 (d11432 v h) b2 (neg2 b84) b136
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b285 : ¬ v 285 := u3x0 (d12426 v h) (neg2 b138) (neg2 b173)
  have b91 : ¬ v 91 := u3x1 h.g9.c768 (neg2 b138) b2
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b25 : ¬ v 25 := u4x2 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b26)
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b32 : ¬ v 32 := u4x3 h.g3.c321 (neg2 b18) (neg2 b24) (neg2 b26)
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b411 : ¬ v 411 := u4x0 (d12819 v h) (neg2 b382) (neg2 b24) (neg2 b17)
  have b443 : ¬ v 443 := u3x1 (d10454 v h) b411 (neg2 b138)
  have b58 : v 58 := u23x0 (d12820 v h) b443 b411 b612 (neg2 b24) (neg2 b17) b444 (neg2 b26) (neg2 b62) b509 b507 (neg2 b6) b123 b118 b285 (neg2 b29) b119 b2 (neg2 b36) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b84)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b237 : ¬ v 237 := u2x0 h.g13.c1131 b87
  have b579 : ¬ v 579 := u2x0 (d8417 v h) b25
  have b77 : v 77 := u2x0 h.g18.c1653 (neg2 b60)
  have b33 : ¬ v 33 := u4x2 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b34)
  have b37 : ¬ v 37 := u4x3 h.g5.c430 (neg2 b26) (neg2 b29) (neg2 b34)
  have b28 : ¬ v 28 := u4x1 h.g5.c429 (neg2 b26) (neg2 b34) (neg2 b36)
  have b40 : ¬ v 40 := u4x3 h.g4.c349 (neg2 b18) (neg2 b24) (neg2 b34)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b580 : ¬ v 580 := u3x0 h.g35.c3102 (neg2 b62) b28
  have b267 : ¬ v 267 := u2x0 h.g14.c1255 b88
  have b614 : ¬ v 614 := u14x0 (d12821 v h) b267 b40 b37 b33 (neg2 b376) (neg2 b24) (neg2 b26) b509 b507 (neg2 b29) b2 (neg2 b18) (neg2 b60)
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b275 : ¬ v 275 := u5x0 (d10274 v h) b33 b614 b612 (neg2 b102)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b386 : v 386 := u5x3 (d9715 v h) (neg2 b60) (neg2 b376) b385 b2
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b50 : v 50 := u2x1 h.g23.c2081 (neg2 b386)
  have b582 : ¬ v 582 := u3x0 h.g35.c3115 (neg2 b323) b25
  have b52 : ¬ v 52 := u4x3 h.g6.c541 (neg2 b34) (neg2 b36) (neg2 b50)
  have b56 : ¬ v 56 := u4x3 h.g4.c405 (neg2 b18) (neg2 b24) (neg2 b50)
  have b94 : ¬ v 94 := u6x4 (d10210 v h) b32 (neg2 b317) b582 b579 b580
  have b239 : ¬ v 239 := u2x0 h.g13.c1139 b56
  have b238 : ¬ v 238 := u2x0 h.g13.c1134 b94
  exact u6x6 (d9876 v h) b80 (neg2 b77) b52 b238 b237 b239

theorem d12823 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 476 ∨ v 509 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b20 : ¬ v 20 := u6x0 (d12640 v h) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b21 : ¬ v 21 := u4x1 h.g3.c318 (neg2 b18) (neg2 b26) (neg2 b29)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b2 : ¬ v 2 := u7x1 (d12792 v h) (neg2 b36) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b138 : v 138 := u4x1 (d11432 v h) b2 (neg2 b84) b136
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b91 : ¬ v 91 := u3x1 h.g9.c768 (neg2 b138) b2
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b285 : ¬ v 285 := u3x0 (d12426 v h) (neg2 b138) (neg2 b173)
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b288 : ¬ v 288 := u2x0 h.g16.c1381 (neg2 b60)
  have b283 : ¬ v 283 := u2x0 h.g15.c1350 (neg2 b60)
  have b282 : ¬ v 282 := u2x0 h.g15.c1336 (neg2 b60)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b25 : ¬ v 25 := u4x2 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b26)
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b328 : ¬ v 328 := u3x0 h.g19.c1702 (neg2 b101) b25
  have b280 : ¬ v 280 := u3x0 h.g15.c1330 (neg2 b101) b25
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b32 : ¬ v 32 := u4x3 h.g3.c321 (neg2 b18) (neg2 b24) (neg2 b26)
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b411 : ¬ v 411 := u4x0 (d12819 v h) (neg2 b382) (neg2 b24) (neg2 b17)
  have b443 : ¬ v 443 := u3x1 (d10454 v h) b411 (neg2 b138)
  have b58 : v 58 := u23x0 (d12820 v h) b443 b411 b612 (neg2 b24) (neg2 b17) b444 (neg2 b26) (neg2 b62) b509 b507 (neg2 b6) b123 b118 b285 (neg2 b29) b119 b2 (neg2 b36) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b84)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b7 : v 7 := u19x1 (d12816 v h) (neg2 b378) (neg2 b24) b280 b328 (neg2 b17) b21 (neg2 b476) b509 b507 (neg2 b138) b2 (neg2 b36) b20 (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b84)
  have b34 : ¬ v 34 := u9x0 (d12822 v h) (neg2 b17) (neg2 b476) b509 (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b281 : ¬ v 281 := u7x2 (d10017 v h) (neg2 b84) b2 b286 b283 b282 b285
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b445 : v 445 := u5x2 (d10345 v h) b21 (neg2 b347) b443 b444
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b8 : v 8 := u5x1 (d10422 v h) (neg2 b62) b414 b413 b411
  have b5 : ¬ v 5 := u4x0 h.g0.c14 (neg2 b7) (neg2 b6) (neg2 b8)
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  exact u7x7 (d10023 v h) b5 (neg2 b84) b292 b291 b289 b288 (neg2 b287)

theorem d12824 (v : Nat → Prop) (h : Inputs v) : v 24 ∨ v 81 ∨ ¬ v 34 ∨ v 21 ∨ ¬ v 26 ∨ v 80 ∨ v 20 ∨ v 258 ∨ v 223 ∨ ¬ v 73 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : ¬ v 24 := fun z => rejected (Or.inl z)
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b258 : ¬ v 258 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b223 : ¬ v 223 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b222 : v 222 := u6x5 (d9864 v h) b80 (neg2 b73) b224 b223 b20
  have b257 : v 257 := u6x4 (d9888 v h) b81 (neg2 b73) b259 b21 b258
  have b87 : v 87 := u2x1 h.g12.c1089 (neg2 b222)
  have b88 : v 88 := u2x1 h.g14.c1227 (neg2 b257)
  have b25 : v 25 := u3x2 h.g7.c625 (neg2 b69) (neg2 b87)
  have b33 : v 33 := u3x2 h.g7.c626 (neg2 b69) (neg2 b88)
  exact u4x4 h.g5.c421 (neg2 b25) (neg2 b26) (neg2 b33) (neg2 b34)

theorem d12825 (v : Nat → Prop) (h : Inputs v) : v 445 ∨ ¬ v 614 ∨ ¬ v 378 ∨ ¬ v 34 ∨ v 7 ∨ v 17 ∨ v 576 ∨ v 444 ∨ v 373 ∨ ¬ v 93 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b445 : ¬ v 445 := fun z => rejected (Or.inl z)
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b323 : ¬ v 323 := u4x1 (d10440 v h) b17 b445 b444
  have b35 : v 35 := u3x2 h.g39.c3455 (neg2 b614) (neg2 b335)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b19 : ¬ v 19 := u4x1 h.g4.c344 (neg2 b18) (neg2 b34) (neg2 b35)
  have b374 : v 374 := u5x2 (d10305 v h) b7 (neg2 b378) b375 b373
  have b275 : ¬ v 275 := u6x0 (d12004 v h) b576 b444 b17 b19 (neg2 b93)
  exact u2x2 h.g23.c2056 (neg2 b374) b275

theorem d12826 (v : Nat → Prop) (h : Inputs v) : ¬ v 614 ∨ v 607 ∨ ¬ v 378 ∨ v 608 ∨ ¬ v 34 ∨ v 7 ∨ v 17 ∨ v 576 ∨ v 444 ∨ ¬ v 26 ∨ v 373 ∨ ¬ v 101 ∨ ¬ v 93 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b607 : ¬ v 607 := fun z => rejected (Or.inr (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b445 : v 445 := u11x0 (d12825 v h) (neg2 b614) (neg2 b378) (neg2 b34) b7 b17 b576 b444 b373 (neg2 b93) (neg2 b18)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b275 : ¬ v 275 := u3x1 h.g26.c2309 (neg2 b445) b17
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : v 375 := u5x3 (d10305 v h) b7 (neg2 b378) b374 b373
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b33 : v 33 := u3x2 h.g39.c3453 (neg2 b614) (neg2 b323)
  have b19 : v 19 := u7x5 (d12003 v h) (neg2 b323) b576 b444 b17 b575 (neg2 b93)
  have b25 : ¬ v 25 := u4x0 h.g5.c421 (neg2 b26) (neg2 b33) (neg2 b34)
  have b27 : ¬ v 27 := u4x3 h.g3.c316 (neg2 b18) (neg2 b19) (neg2 b26)
  have b610 : ¬ v 610 := u3x0 h.g38.c3412 (neg2 b323) b25
  exact u6x6 (d10268 v h) b27 (neg2 b287) b610 b608 (neg2 b101) b607

theorem d12827 (v : Nat → Prop) (h : Inputs v) : v 445 ∨ v 614 ∨ ¬ v 378 ∨ v 608 ∨ v 37 ∨ ¬ v 34 ∨ v 7 ∨ v 17 ∨ v 21 ∨ v 576 ∨ v 444 ∨ ¬ v 26 ∨ v 509 ∨ v 507 ∨ v 373 ∨ ¬ v 101 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 := by
  apply Classical.byContradiction
  intro rejected
  have b445 : ¬ v 445 := fun z => rejected (Or.inl z)
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b347 : ¬ v 347 := u5x1 (d10345 v h) b21 b445 b443 b444
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b323 : ¬ v 323 := u4x1 (d10440 v h) b17 b445 b444
  have b508 : v 508 := u4x2 (d10119 v h) b347 b509 b507
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b374 : v 374 := u5x2 (d10305 v h) b7 (neg2 b378) b375 b373
  have b612 : ¬ v 612 := u3x0 h.g39.c3441 (neg2 b63) b37
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b19 : v 19 := u6x4 (d12004 v h) (neg2 b275) b576 b444 b17 (neg2 b93)
  have b33 : v 33 := u5x1 (d10274 v h) (neg2 b275) b614 b612 (neg2 b102)
  have b27 : ¬ v 27 := u4x3 h.g3.c316 (neg2 b18) (neg2 b19) (neg2 b26)
  have b25 : ¬ v 25 := u4x0 h.g5.c421 (neg2 b26) (neg2 b33) (neg2 b34)
  have b610 : ¬ v 610 := u3x0 h.g38.c3414 (neg2 b335) b27
  exact u5x5 (d10488 v h) b25 (neg2 b275) b610 b608 (neg2 b101)

theorem d12828 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ v 608 ∨ v 28 ∨ v 37 ∨ ¬ v 34 ∨ v 7 ∨ v 17 ∨ v 21 ∨ v 576 ∨ v 444 ∨ ¬ v 26 ∨ v 509 ∨ v 507 ∨ v 540 ∨ v 373 ∨ ¬ v 101 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inl z))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b539 : ¬ v 539 := u3x0 h.g30.c2673 (neg2 b378) b7
  have b607 : ¬ v 607 := u3x0 h.g38.c3390 (neg2 b378) b28
  have b614 : ¬ v 614 := u14x0 (d12826 v h) b607 (neg2 b378) b608 (neg2 b34) b7 b17 b576 b444 (neg2 b26) b373 (neg2 b101) (neg2 b93) (neg2 b18)
  have b445 : v 445 := u19x0 (d12827 v h) b614 (neg2 b378) b608 b37 (neg2 b34) b7 b17 b21 b576 b444 (neg2 b26) b509 b507 b373 (neg2 b101) (neg2 b93) (neg2 b18) (neg2 b102)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b275 : ¬ v 275 := u3x1 h.g26.c2309 (neg2 b445) b17
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : v 375 := u5x3 (d10305 v h) b7 (neg2 b378) b374 b373
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b19 : v 19 := u7x5 (d12003 v h) (neg2 b323) b576 b444 b17 b575 (neg2 b93)
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b27 : ¬ v 27 := u4x3 h.g3.c316 (neg2 b18) (neg2 b19) (neg2 b26)
  have b542 : v 542 := u7x4 (d11388 v h) (neg2 b311) (neg2 b445) b539 b540 (neg2 b84) (neg2 b19)
  have b610 : v 610 := u6x2 (d10268 v h) b27 (neg2 b287) b608 (neg2 b101) b607
  have b353 : v 353 := u2x1 h.g31.c2694 (neg2 b542)
  have b1 : v 1 := u3x2 h.g31.c2695 (neg2 b542) (neg2 b323)
  have b25 : v 25 := u3x2 h.g38.c3412 (neg2 b610) (neg2 b323)
  have b30 : v 30 := u3x2 h.g38.c3417 (neg2 b610) (neg2 b353)
  have b11 : v 11 := u3x2 h.g23.c2069 (neg2 b375) (neg2 b353)
  exact u4x4 h.g0.c61 (neg2 b1) (neg2 b11) (neg2 b25) (neg2 b30)

theorem d12829 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 114 ∨ v 7 ∨ v 17 ∨ v 576 ∨ v 444 ∨ ¬ v 26 ∨ ¬ v 62 ∨ v 509 ∨ v 507 ∨ v 123 ∨ v 118 ∨ v 540 ∨ v 373 ∨ ¬ v 29 ∨ ¬ v 101 ∨ ¬ v 36 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))
  have b21 : ¬ v 21 := u4x1 h.g3.c318 (neg2 b18) (neg2 b26) (neg2 b29)
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b37 : ¬ v 37 := u4x3 h.g5.c430 (neg2 b26) (neg2 b29) (neg2 b34)
  have b28 : ¬ v 28 := u4x1 h.g5.c429 (neg2 b26) (neg2 b34) (neg2 b36)
  have b608 : ¬ v 608 := u3x0 h.g38.c3399 (neg2 b62) b28
  have b378 : ¬ v 378 := u20x0 (d12828 v h) b608 b28 b37 (neg2 b34) b7 b17 b21 b576 b444 (neg2 b26) b509 b507 b540 b373 (neg2 b101) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b84)
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b38 : ¬ v 38 := u4x3 h.g4.c347 (neg2 b18) (neg2 b22) (neg2 b34)
  have b30 : ¬ v 30 := u4x3 h.g3.c319 (neg2 b18) (neg2 b22) (neg2 b26)
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  have b117 : ¬ v 117 := u2x0 h.g7.c677 b30
  have b33 : v 33 := u6x3 (d9796 v h) b58 (neg2 b75) b124 b123 b122
  have b25 : v 25 := u6x4 (d9793 v h) b58 (neg2 b74) b119 b117 b118
  exact u4x4 h.g5.c421 (neg2 b25) (neg2 b26) (neg2 b33) (neg2 b34)

theorem d12830 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 476 ∨ v 509 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b17 : ¬ v 17 := u8x0 (d12823 v h) (neg2 b476) b509 (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b20 : ¬ v 20 := u6x0 (d12640 v h) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b21 : ¬ v 21 := u4x1 h.g3.c318 (neg2 b18) (neg2 b26) (neg2 b29)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b2 : ¬ v 2 := u7x1 (d12792 v h) (neg2 b36) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b138 : v 138 := u4x1 (d11432 v h) b2 (neg2 b84) b136
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b91 : ¬ v 91 := u3x1 h.g9.c768 (neg2 b138) b2
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b285 : ¬ v 285 := u3x0 (d12426 v h) (neg2 b138) (neg2 b173)
  have b540 : ¬ v 540 := u3x0 h.g31.c2680 (neg2 b60) b2
  have b373 : ¬ v 373 := u3x0 h.g23.c2049 (neg2 b60) b2
  have b100 : ¬ v 100 := u5x0 (d10322 v h) b20 b208 b207 b206
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b283 : ¬ v 283 := u2x0 h.g15.c1350 (neg2 b60)
  have b282 : ¬ v 282 := u2x0 h.g15.c1336 (neg2 b60)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b98 : ¬ v 98 := u5x0 (d10323 v h) b7 b208 b207 b206
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b34 : ¬ v 34 := u22x0 (d12829 v h) b114 b7 b17 b576 b444 (neg2 b26) (neg2 b62) b509 b507 b123 b118 b540 b373 (neg2 b29) (neg2 b101) (neg2 b36) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b84)
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b281 : ¬ v 281 := u7x2 (d10017 v h) (neg2 b84) b2 b286 b283 b282 b285
  have b426 : ¬ v 426 := u2x0 h.g25.c2227 b329
  have b578 : ¬ v 578 := u3x0 h.g35.c3078 (neg2 b347) b21
  have b445 : v 445 := u5x2 (d10345 v h) b21 (neg2 b347) b443 b444
  have b425 : ¬ v 425 := u2x0 h.g25.c2224 b281
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b275 : ¬ v 275 := u5x0 (d10482 v h) b17 b576 b578 (neg2 b93)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b23 : v 23 := u3x2 h.g26.c2314 (neg2 b445) (neg2 b311)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b19 : v 19 := u6x0 (d10203 v h) (neg2 b287) b576 b578 b575 (neg2 b93)
  have b31 : ¬ v 31 := u4x3 h.g3.c320 (neg2 b18) (neg2 b23) (neg2 b26)
  have b27 : ¬ v 27 := u4x3 h.g3.c316 (neg2 b18) (neg2 b19) (neg2 b26)
  have b188 : ¬ v 188 := u2x0 h.g11.c956 b31
  have b61 : ¬ v 61 := u3x1 h.g27.c2429 (neg2 b476) b27
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b79 : v 79 := u6x0 (d9841 v h) (neg2 b74) b189 b188 b187 b27
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b539 : ¬ v 539 := u2x0 h.g30.c2665 (neg2 b79)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b375 : v 375 := u4x2 (d10299 v h) (neg2 b79) b374 b373
  have b214 : v 214 := u6x5 (d9856 v h) b80 (neg2 b57) b7 b213 b212
  have b542 : v 542 := u7x4 (d11388 v h) (neg2 b311) (neg2 b445) b539 b540 (neg2 b84) (neg2 b19)
  have b8 : v 8 := u5x2 (d9909 v h) (neg2 b62) (neg2 b378) b426 b425
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b1 : v 1 := u3x2 h.g31.c2695 (neg2 b542) (neg2 b323)
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b33 : v 33 := u4x1 (d10463 v h) (neg2 b323) b509 b508
  have b40 : ¬ v 40 := u4x3 h.g1.c91 (neg2 b1) (neg2 b15) (neg2 b33)
  exact u8x8 (d5263 v h) (neg2 b60) b443 (neg2 b377) b444 (neg2 b102) b34 b35 b40

theorem d12831 (v : Nat → Prop) (h : Inputs v) : v 445 ∨ ¬ v 614 ∨ ¬ v 34 ∨ ¬ v 7 ∨ v 17 ∨ v 576 ∨ v 444 ∨ ¬ v 26 ∨ ¬ v 476 ∨ v 373 ∨ ¬ v 36 ∨ ¬ v 93 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b445 : ¬ v 445 := fun z => rejected (Or.inl z)
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b323 : ¬ v 323 := u4x1 (d10440 v h) b17 b445 b444
  have b35 : v 35 := u3x2 h.g39.c3455 (neg2 b614) (neg2 b335)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b19 : ¬ v 19 := u4x1 h.g4.c344 (neg2 b18) (neg2 b34) (neg2 b35)
  have b5 : ¬ v 5 := u4x0 h.g1.c98 (neg2 b7) (neg2 b35) (neg2 b36)
  have b27 : ¬ v 27 := u4x1 h.g5.c428 (neg2 b26) (neg2 b34) (neg2 b35)
  have b275 : ¬ v 275 := u6x0 (d12004 v h) b576 b444 b17 b19 (neg2 b93)
  have b61 : ¬ v 61 := u3x1 h.g27.c2429 (neg2 b476) b27
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  exact u5x5 (d10304 v h) b5 (neg2 b377) b374 b375 b373

theorem d12832 (v : Nat → Prop) (h : Inputs v) : v 375 ∨ v 374 ∨ ¬ v 445 ∨ ¬ v 382 ∨ ¬ v 24 ∨ ¬ v 614 ∨ ¬ v 7 ∨ v 192 ∨ v 182 ∨ v 575 ∨ v 576 ∨ v 184 ∨ v 179 ∨ v 2 ∨ v 207 ∨ v 208 ∨ ¬ v 93 ∨ v 194 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b375 : ¬ v 375 := fun z => rejected (Or.inl z)
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inl z))
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b182 : ¬ v 182 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b184 : ¬ v 184 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b373 : ¬ v 373 := u3x0 h.g23.c2049 (neg2 b60) b2
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b79 : ¬ v 79 := u4x0 (d10299 v h) b374 b375 b373
  have b78 : ¬ v 78 := u4x0 (d10298 v h) b374 b375 b373
  have b15 : v 15 := u5x0 (d10308 v h) (neg2 b382) b374 b375 b373
  have b8 : ¬ v 8 := u11x2 (d12697 v h) b79 (neg2 b7) b192 b184 b179 b182 (neg2 b36) b194 (neg2 b60) b177
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b143 : v 143 := u6x3 (d9808 v h) b78 (neg2 b57) b144 b2 b142
  have b13 : v 13 := u2x1 h.g9.c790 (neg2 b143)
  have b39 : ¬ v 39 := u4x3 h.g1.c105 (neg2 b7) (neg2 b13) (neg2 b36)
  have b23 : ¬ v 23 := u4x2 h.g0.c56 (neg2 b13) (neg2 b15) (neg2 b24)
  have b359 : ¬ v 359 := u3x1 h.g39.c3459 (neg2 b614) b39
  have b311 : ¬ v 311 := u3x1 h.g26.c2314 (neg2 b445) b23
  have b578 : ¬ v 578 := u2x0 h.g35.c3073 b359
  exact u5x5 (d10199 v h) b311 b576 b578 b575 (neg2 b93)

theorem d12833 (v : Nat → Prop) (h : Inputs v) : ¬ v 614 ∨ ¬ v 34 ∨ ¬ v 7 ∨ v 17 ∨ ¬ v 476 ∨ v 509 ∨ v 2 ∨ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ v 194 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b37 : ¬ v 37 := u4x3 h.g5.c430 (neg2 b26) (neg2 b29) (neg2 b34)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b21 : ¬ v 21 := u4x1 h.g3.c318 (neg2 b18) (neg2 b26) (neg2 b29)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b138 : v 138 := u4x1 (d11432 v h) b2 (neg2 b84) b136
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b540 : ¬ v 540 := u3x0 h.g31.c2680 (neg2 b60) b2
  have b373 : ¬ v 373 := u3x0 h.g23.c2049 (neg2 b60) b2
  have b100 : ¬ v 100 := u5x0 (d10322 v h) b20 b208 b207 b206
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b347 : ¬ v 347 := u3x1 h.g39.c3457 (neg2 b614) b37
  have b508 : v 508 := u4x2 (d10119 v h) b347 b509 b507
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b24 : v 24 := u11x0 (d12824 v h) b81 (neg2 b34) b21 (neg2 b26) b80 b20 b258 b223 (neg2 b73) (neg2 b69)
  have b32 : ¬ v 32 := u4x3 h.g3.c321 (neg2 b18) (neg2 b24) (neg2 b26)
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b445 : v 445 := u13x0 (d12831 v h) (neg2 b614) (neg2 b34) (neg2 b7) b17 b576 b444 (neg2 b26) (neg2 b476) b373 (neg2 b36) (neg2 b93) (neg2 b18)
  have b275 : ¬ v 275 := u3x1 h.g26.c2309 (neg2 b445) b17
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : v 375 := u20x0 (d12832 v h) b374 (neg2 b445) (neg2 b382) (neg2 b24) (neg2 b614) (neg2 b7) b192 b182 b575 b576 b184 b179 b2 b207 b208 (neg2 b93) b194 (neg2 b60) (neg2 b69)
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b15 : v 15 := u3x2 h.g23.c2071 (neg2 b375) (neg2 b365)
  have b19 : v 19 := u7x5 (d12003 v h) (neg2 b323) b576 b444 b17 b575 (neg2 b93)
  have b33 : v 33 := u3x2 h.g39.c3453 (neg2 b614) (neg2 b323)
  have b5 : ¬ v 5 := u4x0 h.g0.c46 (neg2 b15) (neg2 b19) (neg2 b24)
  have b1 : ¬ v 1 := u4x0 h.g1.c87 (neg2 b7) (neg2 b33) (neg2 b36)
  exact u7x7 (d12609 v h) (neg2 b323) b444 b1 b5 b17 b540 (neg2 b84)

theorem d12834 (v : Nat → Prop) (h : Inputs v) : v 374 ∨ ¬ v 382 ∨ ¬ v 24 ∨ v 612 ∨ v 375 ∨ v 445 ∨ v 614 ∨ ¬ v 7 ∨ v 192 ∨ v 182 ∨ v 443 ∨ v 575 ∨ v 576 ∨ v 444 ∨ v 184 ∨ v 179 ∨ v 2 ∨ v 207 ∨ v 208 ∨ ¬ v 93 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b374 : ¬ v 374 := fun z => rejected (Or.inl z)
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b445 : ¬ v 445 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b182 : ¬ v 182 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b184 : ¬ v 184 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))
  have b373 : ¬ v 373 := u3x0 h.g23.c2049 (neg2 b60) b2
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b79 : ¬ v 79 := u4x0 (d10299 v h) b374 b375 b373
  have b78 : ¬ v 78 := u4x0 (d10298 v h) b374 b375 b373
  have b15 : v 15 := u5x0 (d10308 v h) (neg2 b382) b374 b375 b373
  have b8 : ¬ v 8 := u11x2 (d12697 v h) b79 (neg2 b7) b192 b184 b179 b182 (neg2 b36) b194 (neg2 b60) b177
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b143 : v 143 := u6x3 (d9808 v h) b78 (neg2 b57) b144 b2 b142
  have b13 : v 13 := u2x1 h.g9.c790 (neg2 b143)
  have b39 : ¬ v 39 := u4x3 h.g1.c105 (neg2 b7) (neg2 b13) (neg2 b36)
  have b23 : ¬ v 23 := u4x2 h.g0.c56 (neg2 b13) (neg2 b15) (neg2 b24)
  have b311 : ¬ v 311 := u5x1 (d10277 v h) b39 b614 b612 (neg2 b102)
  have b359 : ¬ v 359 := u5x1 (d10348 v h) b23 b445 b443 b444
  have b578 : v 578 := u5x2 (d10199 v h) b311 b576 b575 (neg2 b93)
  exact u2x2 h.g35.c3073 (neg2 b578) b359

theorem d12835 (v : Nat → Prop) (h : Inputs v) : v 445 ∨ ¬ v 34 ∨ ¬ v 476 ∨ v 509 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b445 : ¬ v 445 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b20 : ¬ v 20 := u6x0 (d12640 v h) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b2 : ¬ v 2 := u7x1 (d12792 v h) (neg2 b36) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b17 : ¬ v 17 := u8x0 (d12823 v h) (neg2 b476) b509 (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b7 : v 7 := u8x0 (d12830 v h) (neg2 b476) b509 (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b614 : ¬ v 614 := u13x0 (d12833 v h) (neg2 b34) (neg2 b7) b17 (neg2 b476) b509 b2 b20 (neg2 b93) (neg2 b18) b194 (neg2 b60) (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b37 : ¬ v 37 := u4x3 h.g5.c430 (neg2 b26) (neg2 b29) (neg2 b34)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b21 : ¬ v 21 := u4x1 h.g3.c318 (neg2 b18) (neg2 b26) (neg2 b29)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b138 : v 138 := u4x1 (d11432 v h) b2 (neg2 b84) b136
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b540 : ¬ v 540 := u3x0 h.g31.c2680 (neg2 b60) b2
  have b100 : ¬ v 100 := u5x0 (d10322 v h) b20 b208 b207 b206
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b347 : ¬ v 347 := u5x1 (d10345 v h) b21 b445 b443 b444
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b323 : ¬ v 323 := u4x1 (d10440 v h) b17 b445 b444
  have b508 : v 508 := u4x2 (d10119 v h) b347 b509 b507
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b612 : ¬ v 612 := u3x0 h.g39.c3441 (neg2 b63) b37
  have b24 : v 24 := u11x0 (d12824 v h) b81 (neg2 b34) b21 (neg2 b26) b80 b20 b258 b223 (neg2 b73) (neg2 b69)
  have b32 : ¬ v 32 := u4x3 h.g3.c321 (neg2 b18) (neg2 b24) (neg2 b26)
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b374 : v 374 := u23x0 (d12834 v h) (neg2 b382) (neg2 b24) b612 b375 b445 b614 (neg2 b7) b192 b182 b443 b575 b576 b444 b184 b179 b2 b207 b208 (neg2 b93) (neg2 b102) (neg2 b60) (neg2 b69)
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b578 : v 578 := u5x3 (d10482 v h) (neg2 b275) b17 b576 (neg2 b93)
  have b19 : v 19 := u6x4 (d12004 v h) (neg2 b275) b576 b444 b17 (neg2 b93)
  have b33 : v 33 := u5x1 (d10274 v h) (neg2 b275) b614 b612 (neg2 b102)
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b1 : ¬ v 1 := u4x0 h.g1.c87 (neg2 b7) (neg2 b33) (neg2 b36)
  have b23 : v 23 := u5x0 (d10348 v h) (neg2 b359) b445 b443 b444
  have b542 : ¬ v 542 := u5x0 (d9176 v h) (neg2 b359) (neg2 b23) (neg2 b19) (neg2 b335)
  exact u5x5 (d8416 v h) (neg2 b275) b542 b1 b540 (neg2 b84)

theorem d12836 (v : Nat → Prop) (h : Inputs v) : v 375 ∨ v 374 ∨ ¬ v 287 ∨ v 614 ∨ ¬ v 34 ∨ ¬ v 7 ∨ ¬ v 476 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b375 : ¬ v 375 := fun z => rejected (Or.inl z)
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inl z))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b20 : ¬ v 20 := u6x0 (d12640 v h) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b21 : ¬ v 21 := u4x1 h.g3.c318 (neg2 b18) (neg2 b26) (neg2 b29)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b2 : ¬ v 2 := u7x1 (d12792 v h) (neg2 b36) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b138 : v 138 := u4x1 (d11432 v h) b2 (neg2 b84) b136
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  have b373 : ¬ v 373 := u3x0 h.g23.c2049 (neg2 b60) b2
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b288 : ¬ v 288 := u2x0 h.g16.c1381 (neg2 b60)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b81 : ¬ v 81 := u4x0 (d10300 v h) b374 b375 b373
  have b82 : ¬ v 82 := u4x0 (d10296 v h) b374 b375 b373
  have b24 : v 24 := u11x0 (d12824 v h) b81 (neg2 b34) b21 (neg2 b26) b80 b20 b258 b223 (neg2 b73) (neg2 b69)
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b32 : ¬ v 32 := u4x3 h.g3.c321 (neg2 b18) (neg2 b24) (neg2 b26)
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b35 : v 35 := u5x0 (d10273 v h) (neg2 b287) b614 b612 (neg2 b102)
  have b5 : ¬ v 5 := u4x0 h.g1.c98 (neg2 b7) (neg2 b35) (neg2 b36)
  have b27 : ¬ v 27 := u4x1 h.g5.c428 (neg2 b26) (neg2 b34) (neg2 b35)
  have b292 : v 292 := u7x2 (d10023 v h) b5 (neg2 b84) b291 b289 b288 (neg2 b287)
  exact u3x3 h.g16.c1420 (neg2 b292) (neg2 b101) b27

theorem d12837 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 476 ∨ v 509 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b7 : v 7 := u8x0 (d12830 v h) (neg2 b476) b509 (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b17 : ¬ v 17 := u8x0 (d12823 v h) (neg2 b476) b509 (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b20 : ¬ v 20 := u6x0 (d12640 v h) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b21 : ¬ v 21 := u4x1 h.g3.c318 (neg2 b18) (neg2 b26) (neg2 b29)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b2 : ¬ v 2 := u7x1 (d12792 v h) (neg2 b36) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b614 : ¬ v 614 := u13x0 (d12833 v h) (neg2 b34) (neg2 b7) b17 (neg2 b476) b509 b2 b20 (neg2 b93) (neg2 b18) b194 (neg2 b60) (neg2 b69)
  have b445 : v 445 := u9x0 (d12835 v h) (neg2 b34) (neg2 b476) b509 (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b275 : ¬ v 275 := u3x1 h.g26.c2309 (neg2 b445) b17
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : v 375 := u12x0 (d12836 v h) b374 (neg2 b287) b614 (neg2 b34) (neg2 b7) (neg2 b476) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b19 : v 19 := u7x5 (d12003 v h) (neg2 b323) b576 b444 b17 b575 (neg2 b93)
  have b35 : ¬ v 35 := u4x3 h.g4.c344 (neg2 b18) (neg2 b19) (neg2 b34)
  have b612 : v 612 := u5x3 (d10273 v h) b35 (neg2 b287) b614 (neg2 b102)
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b81 : ¬ v 81 := u2x1 h.g39.c3436 (neg2 b612)
  have b32 : v 32 := u3x2 h.g28.c2433 (neg2 b476) (neg2 b66)
  have b24 : v 24 := u11x0 (d12824 v h) b81 (neg2 b34) b21 (neg2 b26) b80 b20 b258 b223 (neg2 b73) (neg2 b69)
  exact u4x4 h.g3.c321 (neg2 b18) (neg2 b24) (neg2 b26) (neg2 b32)

theorem d12838 (v : Nat → Prop) (h : Inputs v) : ¬ v 476 ∨ v 509 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inl z))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b20 : ¬ v 20 := u6x0 (d12640 v h) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b2 : ¬ v 2 := u7x1 (d12792 v h) (neg2 b36) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b138 : v 138 := u4x1 (d11432 v h) b2 (neg2 b84) b136
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b540 : ¬ v 540 := u3x0 h.g31.c2680 (neg2 b60) b2
  have b373 : ¬ v 373 := u3x0 h.g23.c2049 (neg2 b60) b2
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b100 : ¬ v 100 := u5x0 (d10322 v h) b20 b208 b207 b206
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b21 : ¬ v 21 := u4x1 h.g3.c318 (neg2 b18) (neg2 b26) (neg2 b29)
  have b17 : ¬ v 17 := u8x0 (d12823 v h) (neg2 b476) b509 (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b7 : v 7 := u8x0 (d12830 v h) (neg2 b476) b509 (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b34 : ¬ v 34 := u8x0 (d12837 v h) (neg2 b476) b509 (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b578 : ¬ v 578 := u3x0 h.g35.c3078 (neg2 b347) b21
  have b445 : v 445 := u5x2 (d10345 v h) b21 (neg2 b347) b443 b444
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b275 : ¬ v 275 := u5x0 (d10482 v h) b17 b576 b578 (neg2 b93)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b23 : v 23 := u3x2 h.g26.c2314 (neg2 b445) (neg2 b311)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b19 : v 19 := u6x0 (d10203 v h) (neg2 b287) b576 b578 b575 (neg2 b93)
  have b31 : ¬ v 31 := u4x3 h.g3.c320 (neg2 b18) (neg2 b23) (neg2 b26)
  have b27 : ¬ v 27 := u4x3 h.g3.c316 (neg2 b18) (neg2 b19) (neg2 b26)
  have b188 : ¬ v 188 := u2x0 h.g11.c956 b31
  have b79 : v 79 := u6x0 (d9841 v h) (neg2 b74) b189 b188 b187 b27
  have b539 : ¬ v 539 := u2x0 h.g30.c2665 (neg2 b79)
  have b375 : v 375 := u4x2 (d10299 v h) (neg2 b79) b374 b373
  have b542 : v 542 := u7x4 (d11388 v h) (neg2 b311) (neg2 b445) b539 b540 (neg2 b84) (neg2 b19)
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b1 : v 1 := u3x2 h.g31.c2695 (neg2 b542) (neg2 b323)
  have b33 : v 33 := u4x1 (d10463 v h) (neg2 b323) b509 b508
  exact u4x4 h.g1.c87 (neg2 b1) (neg2 b7) (neg2 b33) (neg2 b36)

theorem d12839 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 375 ∨ ¬ v 293 ∨ v 373 ∨ v 298 ∨ v 297 ∨ v 294 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inl z))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b298 : ¬ v 298 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b297 : ¬ v 297 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b294 : ¬ v 294 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b295 : v 295 := u7x3 (d10030 v h) b7 (neg2 b84) b298 (neg2 b293) b297 b294
  have b374 : ¬ v 374 := u3x0 h.g23.c2059 (neg2 b293) b7
  have b82 : v 82 := u2x1 h.g16.c1439 (neg2 b295)
  exact u4x4 (d10296 v h) (neg2 b82) b374 b375 b373

theorem d12841 (v : Nat → Prop) (h : Inputs v) : ¬ v 578 ∨ ¬ v 444 ∨ ¬ v 7 ∨ ¬ v 34 ∨ ¬ v 17 ∨ ¬ v 477 ∨ v 508 ∨ v 509 ∨ v 507 ∨ v 373 ∨ ¬ v 29 ∨ ¬ v 36 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b578 : v 578 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b33 : ¬ v 33 := u4x2 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b34)
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b21 : v 21 := u3x2 h.g35.c3078 (neg2 b578) (neg2 b347)
  have b39 : v 39 := u5x0 (d10125 v h) (neg2 b359) b509 b508 b507
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b13 : ¬ v 13 := u4x1 h.g1.c105 (neg2 b7) (neg2 b36) (neg2 b39)
  have b23 : ¬ v 23 := u4x1 h.g4.c348 (neg2 b18) (neg2 b34) (neg2 b39)
  have b275 : ¬ v 275 := u3x1 h.g28.c2435 (neg2 b477) b25
  have b65 : ¬ v 65 := u3x1 h.g26.c2306 (neg2 b444) b23
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  exact u5x5 (d10302 v h) b13 (neg2 b381) b374 b375 b373

theorem d12842 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ ¬ v 7 ∨ ¬ v 34 ∨ ¬ v 17 ∨ ¬ v 477 ∨ v 508 ∨ v 509 ∨ v 507 ∨ v 373 ∨ ¬ v 138 ∨ ¬ v 29 ∨ ¬ v 36 ∨ v 20 ∨ ¬ v 93 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b62 : ¬ v 62 := u3x1 h.g26.c2303 (neg2 b444) b20
  have b413 : ¬ v 413 := u3x1 (d10450 v h) (neg2 b444) (neg2 b138)
  have b414 : ¬ v 414 := u3x1 (d10453 v h) (neg2 b444) (neg2 b138)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b578 : ¬ v 578 := u13x0 (d12841 v h) (neg2 b444) (neg2 b7) (neg2 b34) (neg2 b17) (neg2 b477) b508 b509 b507 b373 (neg2 b29) (neg2 b36) (neg2 b18)
  have b576 : v 576 := u6x2 (d10201 v h) (neg2 b293) b20 b578 b575 (neg2 b93)
  have b411 : v 411 := u6x1 (d12763 v h) (neg2 b576) b413 (neg2 b444) b414 (neg2 b6)
  have b19 : v 19 := u3x2 h.g35.c3060 (neg2 b576) (neg2 b61)
  have b3 : v 3 := u2x1 (d8448 v h) (neg2 b411)
  exact u4x4 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17) (neg2 b19)

theorem d12843 (v : Nat → Prop) (h : Inputs v) : v 378 ∨ ¬ v 7 ∨ v 386 ∨ ¬ v 34 ∨ ¬ v 17 ∨ ¬ v 293 ∨ v 2 ∨ v 297 ∨ v 208 ∨ v 20 ∨ ¬ v 18 ∨ v 194 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : ¬ v 378 := fun z => rejected (Or.inl z)
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b386 : ¬ v 386 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b297 : ¬ v 297 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b100 : ¬ v 100 := u5x0 (d10322 v h) b20 b208 b207 b206
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b77 : v 77 := u2x0 h.g18.c1653 (neg2 b60)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b78 : ¬ v 78 := u2x1 h.g27.c2403 b378
  have b79 : ¬ v 79 := u2x1 h.g27.c2404 b378
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b86 : ¬ v 86 := u7x1 (d10031 v h) b20 b298 b295 (neg2 b293) b297 b294
  have b89 : v 89 := u6x0 (d10028 v h) b298 b295 (neg2 b293) b297 b294
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b41 : v 41 := u3x2 h.g7.c627 (neg2 b69) (neg2 b89)
  have b8 : ¬ v 8 := u11x2 (d12697 v h) b79 (neg2 b7) b192 b184 b179 b182 (neg2 b36) b194 (neg2 b60) b177
  have b42 : ¬ v 42 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b41)
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b85 : ¬ v 85 := u7x1 (d10032 v h) b8 b298 b295 (neg2 b293) b297 b294
  have b385 : ¬ v 385 := u2x0 h.g23.c2078 b42
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b169 : ¬ v 169 := u2x0 h.g10.c861 b99
  have b167 : ¬ v 167 := u2x0 h.g9.c855 b85
  have b376 : ¬ v 376 := u5x1 (d9715 v h) (neg2 b60) b385 b386 b2
  have b143 : v 143 := u6x3 (d9808 v h) b78 (neg2 b57) b144 b2 b142
  have b426 : v 426 := u5x3 (d9911 v h) (neg2 b62) b376 b8 b425
  have b13 : v 13 := u2x1 h.g9.c790 (neg2 b143)
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b55 : ¬ v 55 := u4x3 h.g1.c161 (neg2 b7) (neg2 b13) (neg2 b52)
  have b50 : ¬ v 50 := u4x2 h.g6.c541 (neg2 b34) (neg2 b36) (neg2 b52)
  have b168 : ¬ v 168 := u2x0 h.g10.c860 b55
  exact u6x6 (d9828 v h) b78 (neg2 b77) b168 b169 b167 b50

theorem d12844 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 17 ∨ ¬ v 477 ∨ v 476 ∨ v 509 ∨ v 2 ∨ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ v 194 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b138 : v 138 := u4x1 (d11432 v h) b2 (neg2 b84) b136
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b508 : ¬ v 508 := u6x2 (d10511 v h) b476 b475 b208 b207 b206
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b373 : ¬ v 373 := u3x0 h.g23.c2049 (neg2 b60) b2
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b33 : ¬ v 33 := u4x2 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b34)
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b7 : v 7 := u8x0 (d12839 v h) b375 (neg2 b293) b373 b298 b297 b294 (neg2 b84)
  have b444 : ¬ v 444 := u15x0 (d12842 v h) (neg2 b7) (neg2 b34) (neg2 b17) (neg2 b477) b508 b509 b507 b373 (neg2 b138) (neg2 b29) (neg2 b36) b20 (neg2 b93) (neg2 b18)
  have b378 : v 378 := u14x0 (d12843 v h) (neg2 b7) b386 (neg2 b34) (neg2 b17) (neg2 b293) b2 b297 b208 b20 (neg2 b18) b194 (neg2 b60) (neg2 b69)
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b576 : v 576 := u11x0 (d12765 v h) b444 (neg2 b293) b508 b476 (neg2 b378) b509 b475 b507 b20 (neg2 b93)
  have b21 : v 21 := u5x0 (d10345 v h) (neg2 b347) b445 b443 b444
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b35 : v 35 := u5x0 (d10121 v h) (neg2 b335) b509 b508 b507
  have b275 : ¬ v 275 := u3x1 h.g28.c2435 (neg2 b477) b25
  have b19 : ¬ v 19 := u4x1 h.g4.c344 (neg2 b18) (neg2 b34) (neg2 b35)
  have b5 : ¬ v 5 := u4x0 h.g1.c98 (neg2 b7) (neg2 b35) (neg2 b36)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b61 : ¬ v 61 := u3x1 h.g35.c3060 (neg2 b576) b19
  have b377 : ¬ v 377 := u5x1 (d10304 v h) b5 b374 b375 b373
  exact u2x2 h.g26.c2275 b377 b61

theorem d12845 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 413 ∨ v 414 ∨ ¬ v 17 ∨ ¬ v 293 ∨ ¬ v 347 ∨ v 476 ∨ v 475 ∨ ¬ v 6 ∨ v 540 ∨ v 373 ∨ v 298 ∨ v 20 ∨ ¬ v 93 ∨ v 294 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inl z))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b298 : ¬ v 298 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b294 : ¬ v 294 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b295 : v 295 := u7x3 (d10030 v h) b7 (neg2 b84) b298 (neg2 b293) b297 b294
  have b375 : v 375 := u8x1 (d12839 v h) b7 (neg2 b293) b373 b298 b297 b294 (neg2 b84)
  have b82 : v 82 := u2x1 h.g16.c1439 (neg2 b295)
  have b9 : v 9 := u3x2 h.g23.c2068 (neg2 b375) (neg2 b347)
  have b411 : ¬ v 411 := u2x0 h.g24.c2164 (neg2 b82)
  have b443 : ¬ v 443 := u2x0 h.g26.c2290 (neg2 b82)
  have b378 : v 378 := u2x0 h.g27.c2407 (neg2 b82)
  have b575 : ¬ v 575 := u2x0 h.g34.c3047 (neg2 b82)
  have b1 : v 1 := u8x0 (d12363 v h) b475 b7 b540 b373 b476 (neg2 b378) (neg2 b84)
  have b21 : ¬ v 21 := u4x3 h.g0.c32 (neg2 b1) (neg2 b9) (neg2 b17)
  have b578 : ¬ v 578 := u3x0 h.g35.c3078 (neg2 b347) b21
  have b444 : v 444 := u5x4 (d10345 v h) b21 (neg2 b347) b445 b443
  have b576 : v 576 := u6x2 (d10201 v h) (neg2 b293) b20 b578 b575 (neg2 b93)
  exact u6x6 (d12763 v h) (neg2 b576) b411 b413 (neg2 b444) b414 (neg2 b6)

theorem d12846 (v : Nat → Prop) (h : Inputs v) : ¬ v 578 ∨ v 79 ∨ ¬ v 7 ∨ v 78 ∨ ¬ v 17 ∨ ¬ v 477 ∨ v 508 ∨ v 509 ∨ v 507 ∨ ¬ v 29 ∨ v 179 ∨ v 2 ∨ ¬ v 36 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b578 : v 578 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b138 : v 138 := u4x1 (d11432 v h) b2 (neg2 b84) b136
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b218 : ¬ v 218 := u2x0 h.g12.c1079 (neg2 b92)
  have b373 : ¬ v 373 := u3x0 h.g23.c2049 (neg2 b60) b2
  have b72 : v 72 := u2x0 h.g8.c729 (neg2 b60)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b21 : v 21 := u3x2 h.g35.c3078 (neg2 b578) (neg2 b347)
  have b39 : v 39 := u5x0 (d10125 v h) (neg2 b359) b509 b508 b507
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b13 : ¬ v 13 := u4x1 h.g1.c105 (neg2 b7) (neg2 b36) (neg2 b39)
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b275 : ¬ v 275 := u3x1 h.g28.c2435 (neg2 b477) b25
  have b143 : ¬ v 143 := u2x0 h.g9.c790 b13
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b375 : ¬ v 375 := u3x0 h.g23.c2070 (neg2 b359) b13
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b144 : v 144 := u6x2 (d9808 v h) b78 (neg2 b57) b143 b2 b142
  have b5 : v 5 := u6x4 (d9832 v h) b79 (neg2 b57) b179 b177 b178
  have b80 : ¬ v 80 := u4x0 (d10295 v h) b374 b375 b373
  have b99 : v 99 := u2x1 h.g9.c791 (neg2 b144)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b219 : v 219 := u6x3 (d9860 v h) b80 (neg2 b72) b218 b8 b217
  exact u2x2 h.g12.c1082 (neg2 b219) (neg2 b99)

theorem d12847 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ ¬ v 7 ∨ v 413 ∨ v 414 ∨ ¬ v 17 ∨ ¬ v 477 ∨ v 508 ∨ v 509 ∨ v 2 ∨ v 20 ∨ ¬ v 93 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b78 : ¬ v 78 := u3x0 (d8262 v h) b414 b413
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b138 : v 138 := u4x1 (d11432 v h) b2 (neg2 b84) b136
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b100 : ¬ v 100 := u5x0 (d10322 v h) b20 b208 b207 b206
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b62 : ¬ v 62 := u3x1 h.g26.c2303 (neg2 b444) b20
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b578 : ¬ v 578 := u15x0 (d12846 v h) b79 (neg2 b7) b78 (neg2 b17) (neg2 b477) b508 b509 b507 (neg2 b29) b179 b2 (neg2 b36) (neg2 b60) (neg2 b69)
  have b576 : v 576 := u6x2 (d10201 v h) (neg2 b293) b20 b578 b575 (neg2 b93)
  have b411 : v 411 := u6x1 (d12763 v h) (neg2 b576) b413 (neg2 b444) b414 (neg2 b6)
  have b19 : v 19 := u3x2 h.g35.c3060 (neg2 b576) (neg2 b61)
  have b3 : v 3 := u2x1 (d8448 v h) (neg2 b411)
  exact u4x4 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17) (neg2 b19)

theorem d12848 (v : Nat → Prop) (h : Inputs v) : v 378 ∨ ¬ v 7 ∨ v 78 ∨ v 34 ∨ ¬ v 293 ∨ v 2 ∨ v 297 ∨ v 208 ∨ v 20 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : ¬ v 378 := fun z => rejected (Or.inl z)
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b297 : ¬ v 297 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b100 : ¬ v 100 := u5x0 (d10322 v h) b20 b208 b207 b206
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b79 : ¬ v 79 := u2x1 h.g27.c2404 b378
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b86 : ¬ v 86 := u7x1 (d10031 v h) b20 b298 b295 (neg2 b293) b297 b294
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b8 : ¬ v 8 := u11x2 (d12697 v h) b79 (neg2 b7) b192 b184 b179 b182 (neg2 b36) b194 (neg2 b60) b177
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b85 : ¬ v 85 := u7x1 (d10032 v h) b8 b298 b295 (neg2 b293) b297 b294
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b157 : ¬ v 157 := u2x0 h.g9.c827 b85
  exact u10x10 (d12319 v h) b78 (neg2 b7) b157 b144 b2 b34 (neg2 b36) b159 (neg2 b60) b142

theorem d12849 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 509 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inl z))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b20 : ¬ v 20 := u6x0 (d12640 v h) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b476 : ¬ v 476 := u7x0 (d12838 v h) b509 (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b477 : v 477 := u8x1 (d12813 v h) b476 b509 (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b2 : ¬ v 2 := u7x1 (d12792 v h) (neg2 b36) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b138 : v 138 := u4x1 (d11432 v h) b2 (neg2 b84) b136
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b508 : ¬ v 508 := u6x2 (d10511 v h) b476 b475 b208 b207 b206
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b285 : ¬ v 285 := u3x0 (d12426 v h) (neg2 b138) (neg2 b173)
  have b540 : ¬ v 540 := u3x0 h.g31.c2680 (neg2 b60) b2
  have b373 : ¬ v 373 := u3x0 h.g23.c2049 (neg2 b60) b2
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b283 : ¬ v 283 := u2x0 h.g15.c1350 (neg2 b60)
  have b282 : ¬ v 282 := u2x0 h.g15.c1336 (neg2 b60)
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b34 : ¬ v 34 := u12x0 (d12844 v h) (neg2 b17) (neg2 b477) b476 b509 b2 b20 (neg2 b93) (neg2 b18) b194 (neg2 b60) (neg2 b69)
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  have b281 : ¬ v 281 := u7x2 (d10017 v h) (neg2 b84) b2 b286 b283 b282 b285
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b78 : ¬ v 78 := u3x0 (d8262 v h) b414 b413
  have b7 : v 7 := u16x0 (d12845 v h) b413 b414 (neg2 b17) (neg2 b293) (neg2 b347) b476 b475 (neg2 b6) b540 b373 b298 b20 (neg2 b93) b294 (neg2 b84)
  have b444 : ¬ v 444 := u13x0 (d12847 v h) (neg2 b7) b413 b414 (neg2 b17) (neg2 b477) b508 b509 b2 b20 (neg2 b93) (neg2 b60) (neg2 b69)
  have b378 : v 378 := u12x0 (d12848 v h) (neg2 b7) b78 b34 (neg2 b293) b2 b297 b208 b20 (neg2 b102) (neg2 b60) (neg2 b69)
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b21 : v 21 := u5x0 (d10345 v h) (neg2 b347) b445 b443 b444
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b35 : v 35 := u5x0 (d10121 v h) (neg2 b335) b509 b508 b507
  have b275 : ¬ v 275 := u3x1 h.g28.c2435 (neg2 b477) b25
  have b8 : ¬ v 8 := u4x1 h.g2.c238 (neg2 b6) (neg2 b35) (neg2 b36)
  have b5 : ¬ v 5 := u4x0 h.g1.c98 (neg2 b7) (neg2 b35) (neg2 b36)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b375 : ¬ v 375 := u3x0 h.g23.c2066 (neg2 b335) b5
  have b82 : ¬ v 82 := u4x0 (d10296 v h) b374 b375 b373
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b157 : v 157 := u10x2 (d12319 v h) b78 (neg2 b7) b144 b2 b34 (neg2 b36) b159 (neg2 b60) b142
  have b85 : ¬ v 85 := u7x1 (d10032 v h) b8 b298 b295 (neg2 b293) b297 b294
  exact u2x2 h.g9.c827 (neg2 b157) b85

theorem d12850 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 17 ∨ ¬ v 293 ∨ v 373 ∨ ¬ v 138 ∨ v 2 ∨ v 298 ∨ v 20 ∨ ¬ v 93 ∨ v 294 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b298 : ¬ v 298 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b294 : ¬ v 294 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b295 : v 295 := u7x3 (d10030 v h) b7 (neg2 b84) b298 (neg2 b293) b297 b294
  have b375 : v 375 := u8x1 (d12839 v h) b7 (neg2 b293) b373 b298 b297 b294 (neg2 b84)
  have b82 : v 82 := u2x1 h.g16.c1439 (neg2 b295)
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b329 : ¬ v 329 := u3x1 h.g23.c2065 (neg2 b375) b2
  have b411 : ¬ v 411 := u2x0 h.g24.c2164 (neg2 b82)
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b444 : v 444 := u4x3 (d10440 v h) b17 (neg2 b323) b445
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b576 : v 576 := u6x2 (d10201 v h) (neg2 b293) b20 b578 b575 (neg2 b93)
  have b413 : ¬ v 413 := u3x1 (d10450 v h) (neg2 b444) (neg2 b138)
  exact u6x6 (d12763 v h) (neg2 b576) b411 b413 (neg2 b444) b414 (neg2 b6)

theorem d12851 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ ¬ v 7 ∨ v 192 ∨ v 182 ∨ v 575 ∨ ¬ v 293 ∨ v 508 ∨ v 509 ∨ v 2 ∨ v 20 ∨ ¬ v 93 ∨ v 194 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b182 : ¬ v 182 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b138 : v 138 := u4x1 (d11432 v h) b2 (neg2 b84) b136
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b100 : ¬ v 100 := u5x0 (d10322 v h) b20 b208 b207 b206
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b62 : ¬ v 62 := u3x1 h.g26.c2303 (neg2 b444) b20
  have b413 : ¬ v 413 := u3x1 (d10450 v h) (neg2 b444) (neg2 b138)
  have b78 : ¬ v 78 := u3x1 (d12157 v h) (neg2 b138) (neg2 b444)
  have b414 : ¬ v 414 := u3x1 (d10453 v h) (neg2 b444) (neg2 b138)
  have b8 : ¬ v 8 := u11x2 (d12697 v h) b79 (neg2 b7) b192 b184 b179 b182 (neg2 b36) b194 (neg2 b60) b177
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b576 : ¬ v 576 := u6x0 (d12763 v h) b411 b413 (neg2 b444) b414 (neg2 b6)
  have b143 : v 143 := u6x3 (d9808 v h) b78 (neg2 b57) b144 b2 b142
  have b578 : v 578 := u6x3 (d10201 v h) (neg2 b293) b20 b576 b575 (neg2 b93)
  have b13 : v 13 := u2x1 h.g9.c790 (neg2 b143)
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b39 : ¬ v 39 := u4x3 h.g1.c105 (neg2 b7) (neg2 b13) (neg2 b36)
  exact u5x5 (d10125 v h) b39 (neg2 b359) b509 b508 b507

theorem d12852 (v : Nat → Prop) (h : Inputs v) : v 509 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : ¬ v 509 := fun z => rejected (Or.inl z)
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b20 : ¬ v 20 := u6x0 (d12640 v h) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b2 : ¬ v 2 := u7x1 (d12792 v h) (neg2 b36) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b138 : v 138 := u4x1 (d11432 v h) b2 (neg2 b84) b136
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b333 : ¬ v 333 := u3x0 (d11516 v h) (neg2 b6) (neg2 b138)
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b373 : ¬ v 373 := u3x0 h.g23.c2049 (neg2 b60) b2
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b331 : ¬ v 331 := u2x0 h.g19.c1722 (neg2 b60)
  have b330 : ¬ v 330 := u2x0 h.g19.c1708 (neg2 b60)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b476 : ¬ v 476 := u7x0 (d12838 v h) b509 (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b508 : ¬ v 508 := u6x2 (d10511 v h) b476 b475 b208 b207 b206
  have b477 : v 477 := u8x1 (d12813 v h) b476 b509 (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b17 : ¬ v 17 := u7x0 (d12849 v h) b509 (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b7 : v 7 := u11x0 (d12850 v h) b17 (neg2 b293) b373 (neg2 b138) b2 b298 b20 (neg2 b93) b294 (neg2 b84)
  have b444 : ¬ v 444 := u14x0 (d12851 v h) (neg2 b7) b192 b182 b575 (neg2 b293) b508 b509 b2 b20 (neg2 b93) b194 (neg2 b60) (neg2 b69)
  have b21 : v 21 := u5x0 (d10345 v h) (neg2 b347) b445 b443 b444
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b35 : v 35 := u5x0 (d10121 v h) (neg2 b335) b509 b508 b507
  have b281 : ¬ v 281 := u3x1 h.g28.c2436 (neg2 b477) b26
  have b334 : ¬ v 334 := u3x0 h.g19.c1747 (neg2 b101) b26
  have b8 : ¬ v 8 := u4x1 h.g2.c238 (neg2 b6) (neg2 b35) (neg2 b36)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b329 : ¬ v 329 := u7x4 (d10073 v h) (neg2 b84) b2 b334 b331 b333 b330
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b78 : ¬ v 78 := u3x0 (d8262 v h) b414 b413
  have b143 : v 143 := u6x3 (d9808 v h) b78 (neg2 b57) b144 b2 b142
  have b13 : v 13 := u2x1 h.g9.c790 (neg2 b143)
  have b39 : ¬ v 39 := u4x3 h.g1.c105 (neg2 b7) (neg2 b13) (neg2 b36)
  have b359 : ¬ v 359 := u5x1 (d10125 v h) b39 b509 b508 b507
  have b574 : ¬ v 574 := u2x0 h.g34.c3032 b359
  have b578 : ¬ v 578 := u2x0 h.g35.c3073 b359
  have b576 : v 576 := u6x2 (d10201 v h) (neg2 b293) b20 b578 b575 (neg2 b93)
  have b62 : ¬ v 62 := u3x1 h.g35.c3061 (neg2 b576) b20
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b571 : ¬ v 571 := u3x0 h.g34.c3011 (neg2 b378) b8
  have b572 : v 572 := u6x3 (d10193 v h) b8 (neg2 b293) b574 b571 (neg2 b92)
  have b4 : v 4 := u3x2 h.g34.c3018 (neg2 b572) (neg2 b60)
  have b10 : ¬ v 10 := u4x1 h.g2.c178 (neg2 b4) (neg2 b18) (neg2 b21)
  have b34 : ¬ v 34 := u4x2 h.g2.c232 (neg2 b4) (neg2 b6) (neg2 b35)
  have b546 : ¬ v 546 := u3x0 h.g31.c2740 (neg2 b347) b10
  have b157 : v 157 := u10x2 (d12319 v h) b78 (neg2 b7) b144 b2 b34 (neg2 b36) b159 (neg2 b60) b142
  have b38 : v 38 := u2x1 h.g9.c829 (neg2 b157)
  have b85 : v 85 := u2x1 h.g9.c827 (neg2 b157)
  have b12 : ¬ v 12 := u4x1 h.g2.c240 (neg2 b6) (neg2 b35) (neg2 b38)
  have b544 : v 544 := u6x3 (d10136 v h) b8 (neg2 b293) b546 b543 (neg2 b85)
  have b64 : ¬ v 64 := u5x0 (d10419 v h) b12 b414 b413 b411
  exact u2x2 h.g31.c2718 (neg2 b544) b64

theorem d12853 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 17 ∨ ¬ v 293 ∨ v 476 ∨ v 475 ∨ v 540 ∨ v 373 ∨ ¬ v 138 ∨ v 2 ∨ v 298 ∨ v 20 ∨ ¬ v 93 ∨ v 294 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b298 : ¬ v 298 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b294 : ¬ v 294 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b295 : v 295 := u7x3 (d10030 v h) b7 (neg2 b84) b298 (neg2 b293) b297 b294
  have b375 : v 375 := u8x1 (d12839 v h) b7 (neg2 b293) b373 b298 b297 b294 (neg2 b84)
  have b82 : v 82 := u2x1 h.g16.c1439 (neg2 b295)
  have b329 : ¬ v 329 := u3x1 h.g23.c2065 (neg2 b375) b2
  have b411 : ¬ v 411 := u2x0 h.g24.c2164 (neg2 b82)
  have b443 : ¬ v 443 := u2x0 h.g26.c2290 (neg2 b82)
  have b378 : v 378 := u2x0 h.g27.c2407 (neg2 b82)
  have b539 : ¬ v 539 := u2x0 h.g30.c2668 (neg2 b82)
  have b575 : ¬ v 575 := u2x0 h.g34.c3047 (neg2 b82)
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b1 : v 1 := u8x0 (d12363 v h) b475 b7 b540 b373 b476 (neg2 b378) (neg2 b84)
  have b542 : v 542 := u6x2 (d10128 v h) b7 (neg2 b293) b540 b539 (neg2 b84)
  have b353 : v 353 := u2x1 h.g31.c2694 (neg2 b542)
  have b11 : v 11 := u3x2 h.g23.c2069 (neg2 b375) (neg2 b353)
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b444 : v 444 := u5x4 (d10347 v h) b22 (neg2 b353) b445 b443
  have b578 : ¬ v 578 := u3x0 h.g35.c3079 (neg2 b353) b22
  have b413 : ¬ v 413 := u3x1 (d10450 v h) (neg2 b444) (neg2 b138)
  have b576 : ¬ v 576 := u6x0 (d12763 v h) b411 b413 (neg2 b444) b414 (neg2 b6)
  exact u6x6 (d10201 v h) (neg2 b293) b20 b576 b578 b575 (neg2 b93)

theorem d12854 (v : Nat → Prop) (h : Inputs v) : v 375 ∨ v 374 ∨ v 33 ∨ ¬ v 34 ∨ ¬ v 444 ∨ ¬ v 7 ∨ v 123 ∨ v 373 ∨ ¬ v 36 ∨ ¬ v 18 ∨ v 124 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b375 : ¬ v 375 := fun z => rejected (Or.inl z)
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b58 : ¬ v 58 := u3x0 (d9261 v h) b375 b374
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b11 : ¬ v 11 := u4x1 h.g1.c104 (neg2 b7) (neg2 b36) (neg2 b38)
  have b22 : ¬ v 22 := u4x1 h.g4.c347 (neg2 b18) (neg2 b34) (neg2 b38)
  have b380 : ¬ v 380 := u5x1 (d10303 v h) b11 b374 b375 b373
  have b64 : ¬ v 64 := u3x1 h.g26.c2305 (neg2 b444) b22
  exact u2x2 h.g30.c2653 b380 b64

theorem d12855 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 359 ∨ ¬ v 378 ∨ v 414 ∨ v 413 ∨ ¬ v 444 ∨ ¬ v 7 ∨ ¬ v 17 ∨ ¬ v 477 ∨ ¬ v 509 ∨ ¬ v 6 ∨ v 123 ∨ ¬ v 92 ∨ v 373 ∨ ¬ v 36 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b359 : v 359 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b33 : ¬ v 33 := u4x2 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b34)
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : v 375 := u12x0 (d12854 v h) b374 b33 (neg2 b34) (neg2 b444) (neg2 b7) b123 b373 (neg2 b36) (neg2 b18) b124 (neg2 b75)
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b13 : v 13 := u3x2 h.g23.c2070 (neg2 b375) (neg2 b359)
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  have b39 : ¬ v 39 := u4x3 h.g1.c105 (neg2 b7) (neg2 b13) (neg2 b36)
  have b612 : v 612 := u5x1 (d12729 v h) b614 (neg2 b477) (neg2 b509) (neg2 b102)
  have b65 : ¬ v 65 := u3x1 h.g39.c3443 (neg2 b612) b39
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b35 : v 35 := u3x2 h.g39.c3439 (neg2 b612) (neg2 b61)
  have b572 : ¬ v 572 := u2x0 h.g34.c3015 b65
  have b24 : v 24 := u3x2 h.g26.c2307 (neg2 b444) (neg2 b66)
  have b8 : ¬ v 8 := u4x1 h.g2.c238 (neg2 b6) (neg2 b35) (neg2 b36)
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b571 : ¬ v 571 := u3x0 h.g34.c3011 (neg2 b378) b8
  have b16 : v 16 := u5x1 (d10421 v h) (neg2 b66) b414 b413 b411
  have b574 : v 574 := u6x2 (d10193 v h) b8 (neg2 b293) b572 b571 (neg2 b92)
  have b3 : ¬ v 3 := u4x0 h.g2.c175 (neg2 b16) (neg2 b17) (neg2 b24)
  exact u3x3 h.g34.c3033 (neg2 b574) (neg2 b323) b3

theorem d12856 (v : Nat → Prop) (h : Inputs v) : v 576 ∨ ¬ v 444 ∨ ¬ v 7 ∨ ¬ v 17 ∨ ¬ v 477 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b576 : ¬ v 576 := fun z => rejected (Or.inl z)
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b20 : ¬ v 20 := u6x0 (d12640 v h) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b62 : ¬ v 62 := u3x1 h.g26.c2303 (neg2 b444) b20
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b2 : ¬ v 2 := u7x1 (d12792 v h) (neg2 b36) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b138 : v 138 := u4x1 (d11432 v h) b2 (neg2 b84) b136
  have b414 : ¬ v 414 := u3x1 (d10453 v h) (neg2 b444) (neg2 b138)
  have b78 : ¬ v 78 := u3x1 (d12157 v h) (neg2 b138) (neg2 b444)
  have b413 : ¬ v 413 := u3x1 (d10450 v h) (neg2 b444) (neg2 b138)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b509 : v 509 := u6x0 (d12852 v h) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b91 : ¬ v 91 := u3x1 h.g9.c768 (neg2 b138) b2
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b540 : ¬ v 540 := u3x0 h.g31.c2680 (neg2 b60) b2
  have b373 : ¬ v 373 := u3x0 h.g23.c2049 (neg2 b60) b2
  have b100 : ¬ v 100 := u5x0 (d10322 v h) b20 b208 b207 b206
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b578 : v 578 := u6x3 (d10201 v h) (neg2 b293) b20 b576 b575 (neg2 b93)
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b34 : ¬ v 34 := u18x0 (d12855 v h) (neg2 b359) (neg2 b378) b414 b413 (neg2 b444) (neg2 b7) (neg2 b17) (neg2 b477) (neg2 b509) (neg2 b6) b123 (neg2 b92) b373 (neg2 b36) (neg2 b18) (neg2 b102) (neg2 b75)
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b614 : v 614 := u5x0 (d12729 v h) b612 (neg2 b477) (neg2 b509) (neg2 b102)
  have b39 : v 39 := u6x0 (d12628 v h) b576 (neg2 b614) b575 (neg2 b509) (neg2 b93)
  have b542 : ¬ v 542 := u5x4 (d9192 v h) (neg2 b359) (neg2 b614) (neg2 b36) (neg2 b7)
  have b13 : ¬ v 13 := u4x1 h.g1.c105 (neg2 b7) (neg2 b36) (neg2 b39)
  have b143 : ¬ v 143 := u2x0 h.g9.c790 b13
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b539 : ¬ v 539 := u2x1 (d11127 v h) b13
  have b144 : v 144 := u6x2 (d9808 v h) b78 (neg2 b57) b143 b2 b142
  have b5 : v 5 := u6x4 (d9832 v h) b79 (neg2 b57) b179 b177 b178
  have b9 : v 9 := u6x0 (d10133 v h) (neg2 b299) b542 b540 b539 (neg2 b84)
  have b99 : v 99 := u2x1 h.g9.c791 (neg2 b144)
  have b10 : ¬ v 10 := u4x3 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6)
  exact u5x5 (d10005 v h) (neg2 b99) b10 b243 b242 b241

theorem d12857 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ ¬ v 7 ∨ ¬ v 17 ∨ ¬ v 477 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b20 : ¬ v 20 := u6x0 (d12640 v h) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b2 : ¬ v 2 := u7x1 (d12792 v h) (neg2 b36) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b138 : v 138 := u4x1 (d11432 v h) b2 (neg2 b84) b136
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b413 : ¬ v 413 := u3x1 (d10450 v h) (neg2 b444) (neg2 b138)
  have b414 : ¬ v 414 := u3x1 (d10453 v h) (neg2 b444) (neg2 b138)
  have b576 : v 576 := u10x0 (d12856 v h) (neg2 b444) (neg2 b7) (neg2 b17) (neg2 b477) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b411 : v 411 := u6x1 (d12763 v h) (neg2 b576) b413 (neg2 b444) b414 (neg2 b6)
  have b19 : v 19 := u3x2 h.g35.c3060 (neg2 b576) (neg2 b61)
  have b3 : v 3 := u2x1 (d8448 v h) (neg2 b411)
  exact u4x4 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17) (neg2 b19)

theorem d12858 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ v 33 ∨ ¬ v 34 ∨ v 576 ∨ v 444 ∨ ¬ v 477 ∨ v 476 ∨ ¬ v 509 ∨ v 475 ∨ v 373 ∨ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b614 : ¬ v 614 := u10x3 (d12786 v h) b576 b444 (neg2 b378) (neg2 b293) b476 (neg2 b509) b475 b20 (neg2 b93)
  have b19 : v 19 := u8x6 (d6887 v h) (neg2 b378) (neg2 b93) b475 b444 b576 b476 b20
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b578 : v 578 := u6x3 (d10201 v h) (neg2 b293) b20 b576 b575 (neg2 b93)
  have b612 : v 612 := u5x1 (d12729 v h) b614 (neg2 b477) (neg2 b509) (neg2 b102)
  have b35 : ¬ v 35 := u4x3 h.g4.c344 (neg2 b18) (neg2 b19) (neg2 b34)
  have b390 : ¬ v 390 := u2x0 h.g23.c2091 (neg2 b335)
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b59 : ¬ v 59 := u3x1 h.g39.c3437 (neg2 b612) b33
  have b61 : ¬ v 61 := u3x1 h.g39.c3439 (neg2 b612) b35
  have b23 : v 23 := u5x0 (d10348 v h) (neg2 b359) b445 b443 b444
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b39 : ¬ v 39 := u4x3 h.g4.c348 (neg2 b18) (neg2 b23) (neg2 b34)
  have b5 : v 5 := u5x3 (d9716 v h) b59 (neg2 b377) b390 b389
  have b65 : ¬ v 65 := u3x1 h.g39.c3443 (neg2 b612) b39
  have b13 : ¬ v 13 := u4x1 h.g0.c45 (neg2 b5) (neg2 b19) (neg2 b23)
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  have b375 : ¬ v 375 := u3x0 h.g23.c2070 (neg2 b359) b13
  exact u5x5 (d10302 v h) b13 (neg2 b381) b374 b375 b373

theorem d12859 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 576 ∨ ¬ v 17 ∨ v 476 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b509 : v 509 := u6x0 (d12852 v h) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b20 : ¬ v 20 := u6x0 (d12640 v h) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b2 : ¬ v 2 := u7x1 (d12792 v h) (neg2 b36) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b138 : v 138 := u4x1 (d11432 v h) b2 (neg2 b84) b136
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b477 : v 477 := u7x0 (d10375 v h) b476 b475 (neg2 b509) b208 b207 b206
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b373 : ¬ v 373 := u3x0 h.g23.c2049 (neg2 b60) b2
  have b540 : ¬ v 540 := u3x0 h.g31.c2680 (neg2 b60) b2
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b7 : v 7 := u14x0 (d12853 v h) (neg2 b17) (neg2 b293) b476 b475 b540 b373 (neg2 b138) b2 b298 b20 (neg2 b93) b294 (neg2 b84)
  have b444 : ¬ v 444 := u9x0 (d12857 v h) (neg2 b7) (neg2 b17) (neg2 b477) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b324 : ¬ v 324 := u2x0 h.g18.c1663 (neg2 b60)
  have b33 : ¬ v 33 := u4x2 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b34)
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b378 : ¬ v 378 := u14x0 (d12858 v h) b33 (neg2 b34) b576 b444 (neg2 b477) b476 (neg2 b509) b475 b373 b20 (neg2 b93) (neg2 b18) (neg2 b102)
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b386 : v 386 := u14x2 (d12843 v h) b378 (neg2 b7) (neg2 b34) (neg2 b17) (neg2 b293) b2 b297 b208 b20 (neg2 b18) b194 (neg2 b60) (neg2 b69)
  have b325 : ¬ v 325 := u2x0 h.g19.c1676 b83
  have b50 : v 50 := u2x1 h.g23.c2081 (neg2 b386)
  have b323 : v 323 := u2x1 h.g23.c2079 (neg2 b386)
  have b49 : ¬ v 49 := u4x2 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b50)
  have b52 : ¬ v 52 := u4x3 h.g6.c541 (neg2 b34) (neg2 b36) (neg2 b50)
  have b591 : ¬ v 591 := u2x0 (d8452 v h) b49
  have b90 : ¬ v 90 := u3x1 h.g7.c628 (neg2 b69) b49
  have b592 : ¬ v 592 := u3x0 h.g36.c3226 (neg2 b62) b52
  have b97 : ¬ v 97 := u5x2 (d10232 v h) b52 (neg2 b293) b592 b591
  have b327 : v 327 := u6x4 (d10063 v h) b90 b328 b325 b324 (neg2 b323)
  exact u2x2 h.g19.c1691 (neg2 b327) b97

theorem d12860 (v : Nat → Prop) (h : Inputs v) : v 576 ∨ ¬ v 17 ∨ v 476 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b576 : ¬ v 576 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b509 : v 509 := u6x0 (d12852 v h) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b20 : ¬ v 20 := u6x0 (d12640 v h) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b2 : ¬ v 2 := u7x1 (d12792 v h) (neg2 b36) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b138 : v 138 := u4x1 (d11432 v h) b2 (neg2 b84) b136
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b477 : v 477 := u7x0 (d10375 v h) b476 b475 (neg2 b509) b208 b207 b206
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b373 : ¬ v 373 := u3x0 h.g23.c2049 (neg2 b60) b2
  have b540 : ¬ v 540 := u3x0 h.g31.c2680 (neg2 b60) b2
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b7 : v 7 := u14x0 (d12853 v h) (neg2 b17) (neg2 b293) b476 b475 b540 b373 (neg2 b138) b2 b298 b20 (neg2 b93) b294 (neg2 b84)
  have b444 : ¬ v 444 := u9x0 (d12857 v h) (neg2 b7) (neg2 b17) (neg2 b477) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b333 : ¬ v 333 := u3x0 (d11516 v h) (neg2 b6) (neg2 b138)
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b331 : ¬ v 331 := u2x0 h.g19.c1722 (neg2 b60)
  have b330 : ¬ v 330 := u2x0 h.g19.c1708 (neg2 b60)
  have b34 : ¬ v 34 := u9x0 (d12859 v h) b576 (neg2 b17) b476 (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b281 : ¬ v 281 := u3x1 h.g29.c2562 (neg2 b509) b34
  have b614 : v 614 := u5x0 (d12729 v h) b612 (neg2 b477) (neg2 b509) (neg2 b102)
  have b329 : ¬ v 329 := u7x4 (d10073 v h) (neg2 b84) b2 b334 b331 b333 b330
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b378 : ¬ v 378 := u10x2 (d12786 v h) b576 b444 (neg2 b614) (neg2 b293) b476 (neg2 b509) b475 b20 (neg2 b93)
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b78 : ¬ v 78 := u3x0 (d8262 v h) b414 b413
  exact u12x12 (d12848 v h) b378 (neg2 b7) b78 b34 (neg2 b293) b2 b297 b208 b20 (neg2 b102) (neg2 b60) (neg2 b69)

theorem d12861 (v : Nat → Prop) (h : Inputs v) : v 375 ∨ v 374 ∨ v 33 ∨ ¬ v 34 ∨ ¬ v 576 ∨ ¬ v 7 ∨ v 123 ∨ v 373 ∨ ¬ v 36 ∨ ¬ v 18 ∨ v 124 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b375 : ¬ v 375 := fun z => rejected (Or.inl z)
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b576 : v 576 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b58 : ¬ v 58 := u3x0 (d9261 v h) b375 b374
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b11 : ¬ v 11 := u4x1 h.g1.c104 (neg2 b7) (neg2 b36) (neg2 b38)
  have b22 : ¬ v 22 := u4x1 h.g4.c347 (neg2 b18) (neg2 b34) (neg2 b38)
  have b380 : ¬ v 380 := u5x1 (d10303 v h) b11 b374 b375 b373
  have b64 : ¬ v 64 := u3x1 h.g35.c3063 (neg2 b576) b22
  exact u2x2 h.g30.c2653 b380 b64

theorem d12862 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 576 ∨ ¬ v 7 ∨ ¬ v 17 ∨ ¬ v 477 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b576 : v 576 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b20 : ¬ v 20 := u6x0 (d12640 v h) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b444 : ¬ v 444 := u9x0 (d12857 v h) (neg2 b7) (neg2 b17) (neg2 b477) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b62 : ¬ v 62 := u3x1 h.g35.c3061 (neg2 b576) b20
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b509 : v 509 := u6x0 (d12852 v h) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b2 : ¬ v 2 := u7x1 (d12792 v h) (neg2 b36) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b138 : v 138 := u4x1 (d11432 v h) b2 (neg2 b84) b136
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b91 : ¬ v 91 := u3x1 h.g9.c768 (neg2 b138) b2
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b373 : ¬ v 373 := u3x0 h.g23.c2049 (neg2 b60) b2
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b33 : ¬ v 33 := u4x2 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b34)
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : v 375 := u12x0 (d12861 v h) b374 b33 (neg2 b34) (neg2 b576) (neg2 b7) b123 b373 (neg2 b36) (neg2 b18) b124 (neg2 b75)
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b329 : ¬ v 329 := u3x1 h.g23.c2065 (neg2 b375) b2
  have b5 : v 5 := u3x2 h.g23.c2066 (neg2 b375) (neg2 b335)
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b612 : v 612 := u5x1 (d12729 v h) b614 (neg2 b477) (neg2 b509) (neg2 b102)
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b39 : v 39 := u3x2 h.g39.c3443 (neg2 b612) (neg2 b65)
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b78 : ¬ v 78 := u3x0 (d8262 v h) b414 b413
  have b13 : ¬ v 13 := u4x1 h.g1.c105 (neg2 b7) (neg2 b36) (neg2 b39)
  have b143 : v 143 := u6x3 (d9808 v h) b78 (neg2 b57) b144 b2 b142
  exact u2x2 h.g9.c790 (neg2 b143) b13

theorem d12863 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 476 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inl z))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b20 : ¬ v 20 := u6x0 (d12640 v h) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b509 : v 509 := u6x0 (d12852 v h) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b2 : ¬ v 2 := u7x1 (d12792 v h) (neg2 b36) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b138 : v 138 := u4x1 (d11432 v h) b2 (neg2 b84) b136
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b477 : v 477 := u7x0 (d10375 v h) b476 b475 (neg2 b509) b208 b207 b206
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b333 : ¬ v 333 := u3x0 (d11516 v h) (neg2 b6) (neg2 b138)
  have b218 : ¬ v 218 := u2x0 h.g12.c1079 (neg2 b92)
  have b540 : ¬ v 540 := u3x0 h.g31.c2680 (neg2 b60) b2
  have b373 : ¬ v 373 := u3x0 h.g23.c2049 (neg2 b60) b2
  have b100 : ¬ v 100 := u5x0 (d10322 v h) b20 b208 b207 b206
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b331 : ¬ v 331 := u2x0 h.g19.c1722 (neg2 b60)
  have b330 : ¬ v 330 := u2x0 h.g19.c1708 (neg2 b60)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b72 : v 72 := u2x0 h.g8.c729 (neg2 b60)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b7 : v 7 := u14x0 (d12853 v h) (neg2 b17) (neg2 b293) b476 b475 b540 b373 (neg2 b138) b2 b298 b20 (neg2 b93) b294 (neg2 b84)
  have b444 : ¬ v 444 := u9x0 (d12857 v h) (neg2 b7) (neg2 b17) (neg2 b477) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b576 : v 576 := u8x0 (d12860 v h) (neg2 b17) b476 (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b79 : ¬ v 79 := u2x1 h.g35.c3057 (neg2 b576)
  have b62 : ¬ v 62 := u3x1 h.g35.c3061 (neg2 b576) b20
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b34 : ¬ v 34 := u10x0 (d12862 v h) (neg2 b576) (neg2 b7) (neg2 b17) (neg2 b477) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b281 : ¬ v 281 := u3x1 h.g29.c2562 (neg2 b509) b34
  have b614 : v 614 := u5x0 (d12729 v h) b612 (neg2 b477) (neg2 b509) (neg2 b102)
  have b329 : ¬ v 329 := u7x4 (d10073 v h) (neg2 b84) b2 b334 b331 b333 b330
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b35 : v 35 := u3x2 h.g39.c3455 (neg2 b614) (neg2 b335)
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b78 : ¬ v 78 := u3x0 (d8262 v h) b414 b413
  have b24 : v 24 := u5x0 (d10349 v h) (neg2 b365) b445 b443 b444
  have b8 : ¬ v 8 := u4x1 h.g2.c238 (neg2 b6) (neg2 b35) (neg2 b36)
  have b5 : ¬ v 5 := u4x0 h.g1.c98 (neg2 b7) (neg2 b35) (neg2 b36)
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b178 : v 178 := u6x5 (d9832 v h) b79 (neg2 b57) b179 b177 b5
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b157 : v 157 := u10x2 (d12319 v h) b78 (neg2 b7) b144 b2 b34 (neg2 b36) b159 (neg2 b60) b142
  have b38 : v 38 := u2x1 h.g9.c829 (neg2 b157)
  have b85 : v 85 := u2x1 h.g9.c827 (neg2 b157)
  have b28 : ¬ v 28 := u9x0 (d12017 v h) (neg2 b13) b79 (neg2 b7) (neg2 b38) b189 (neg2 b36) (neg2 b35) (neg2 b74)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b295 : v 295 := u7x3 (d10032 v h) b8 (neg2 b85) b298 (neg2 b293) b297 b294
  have b80 : ¬ v 80 := u3x1 h.g16.c1444 (neg2 b295) b28
  have b219 : v 219 := u6x3 (d9860 v h) b80 (neg2 b72) b218 b8 b217
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  exact u2x2 h.g12.c1083 (neg2 b219) b16

theorem d12864 (v : Nat → Prop) (h : Inputs v) : v 374 ∨ ¬ v 34 ∨ v 364 ∨ ¬ v 444 ∨ v 375 ∨ ¬ v 359 ∨ ¬ v 7 ∨ ¬ v 293 ∨ v 123 ∨ v 373 ∨ v 298 ∨ ¬ v 36 ∨ v 297 ∨ ¬ v 18 ∨ v 124 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b374 : ¬ v 374 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b364 : ¬ v 364 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b359 : v 359 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b298 : ¬ v 298 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b297 : ¬ v 297 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b360 : ¬ v 360 := u2x0 h.g22.c1934 (neg2 b60)
  have b33 : v 33 := u12x2 (d12854 v h) b375 b374 (neg2 b34) (neg2 b444) (neg2 b7) b123 b373 (neg2 b36) (neg2 b18) b124 (neg2 b75)
  have b82 : ¬ v 82 := u4x0 (d10296 v h) b374 b375 b373
  have b83 : ¬ v 83 := u4x0 (d10301 v h) b374 b375 b373
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b90 : v 90 := u5x0 (d10105 v h) b364 (neg2 b359) b361 b360
  have b49 : v 49 := u3x2 h.g7.c628 (neg2 b69) (neg2 b90)
  have b52 : v 52 := u7x0 (d10033 v h) (neg2 b90) b298 b295 (neg2 b293) b297 b294
  exact u4x4 h.g6.c535 (neg2 b33) (neg2 b36) (neg2 b49) (neg2 b52)

theorem d12865 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ v 576 ∨ v 476 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inl z))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b17 : ¬ v 17 := u7x0 (d12863 v h) b476 (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b20 : ¬ v 20 := u6x0 (d12640 v h) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b509 : v 509 := u6x0 (d12852 v h) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b2 : ¬ v 2 := u7x1 (d12792 v h) (neg2 b36) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b138 : v 138 := u4x1 (d11432 v h) b2 (neg2 b84) b136
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b477 : v 477 := u7x0 (d10375 v h) b476 b475 (neg2 b509) b208 b207 b206
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b578 : v 578 := u6x3 (d10201 v h) (neg2 b293) b20 b576 b575 (neg2 b93)
  have b323 : ¬ v 323 := u3x1 h.g35.c3074 (neg2 b578) b17
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b373 : ¬ v 373 := u3x0 h.g23.c2049 (neg2 b60) b2
  have b7 : v 7 := u11x0 (d12850 v h) b17 (neg2 b293) b373 (neg2 b138) b2 b298 b20 (neg2 b93) b294 (neg2 b84)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b91 : ¬ v 91 := u3x1 h.g9.c768 (neg2 b138) b2
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b172 : ¬ v 172 := u2x1 h.g41.c3727 (neg2 b138)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b100 : ¬ v 100 := u5x0 (d10322 v h) b20 b208 b207 b206
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b78 : ¬ v 78 := u3x1 (d12157 v h) (neg2 b138) (neg2 b444)
  have b8 : ¬ v 8 := u11x2 (d12697 v h) b79 (neg2 b7) b192 b184 b179 b182 (neg2 b36) b194 (neg2 b60) b177
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b143 : v 143 := u6x3 (d9808 v h) b78 (neg2 b57) b144 b2 b142
  have b13 : v 13 := u2x1 h.g9.c790 (neg2 b143)
  have b39 : ¬ v 39 := u4x3 h.g1.c105 (neg2 b7) (neg2 b13) (neg2 b36)
  have b193 : ¬ v 193 := u2x0 h.g11.c970 b39
  have b364 : ¬ v 364 := u3x0 h.g22.c1975 (neg2 b102) b39
  have b614 : ¬ v 614 := u6x2 (d12628 v h) b39 b576 b575 (neg2 b509) (neg2 b93)
  have b35 : v 35 := u5x0 (d8224 v h) b193 b172 b192 (neg2 b444)
  have b612 : v 612 := u5x1 (d12729 v h) b614 (neg2 b477) (neg2 b509) (neg2 b102)
  have b34 : v 34 := u3x2 h.g39.c3438 (neg2 b612) (neg2 b60)
  have b374 : v 374 := u17x0 (d12864 v h) (neg2 b34) b364 (neg2 b444) b375 (neg2 b359) (neg2 b7) (neg2 b293) b123 b373 b298 (neg2 b36) b297 (neg2 b18) b124 (neg2 b60) (neg2 b69)
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b9 : v 9 := u3x2 h.g23.c2060 (neg2 b374) (neg2 b299)
  have b33 : v 33 := u3x2 h.g29.c2561 (neg2 b509) (neg2 b275)
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b27 : ¬ v 27 := u4x1 h.g5.c422 (neg2 b25) (neg2 b33) (neg2 b35)
  have b188 : ¬ v 188 := u2x0 h.g11.c956 b31
  exact u6x6 (d9841 v h) b79 (neg2 b74) b189 b188 b187 b27

theorem d12866 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 542 ∨ ¬ v 23 ∨ ¬ v 19 ∨ v 444 ∨ v 375 ∨ v 576 ∨ v 192 ∨ ¬ v 7 ∨ ¬ v 477 ∨ v 476 ∨ ¬ v 509 ∨ v 475 ∨ v 540 ∨ v 373 ∨ ¬ v 36 ∨ v 20 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 75 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b542 : ¬ v 542 := fun z => rejected (Or.inr (Or.inl z))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b35 : ¬ v 35 := u4x3 h.g4.c344 (neg2 b18) (neg2 b19) (neg2 b34)
  have b39 : ¬ v 39 := u4x3 h.g4.c348 (neg2 b18) (neg2 b23) (neg2 b34)
  have b193 : ¬ v 193 := u2x0 h.g11.c970 b39
  have b79 : v 79 := u6x0 (d9844 v h) (neg2 b75) b193 b194 b35 b192
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b374 : v 374 := u4x1 (d10299 v h) (neg2 b79) b375 b373
  have b33 : v 33 := u14x1 (d12858 v h) (neg2 b378) (neg2 b34) b576 b444 (neg2 b477) b476 (neg2 b509) b475 b373 b20 (neg2 b93) (neg2 b18) (neg2 b102)
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b1 : ¬ v 1 := u4x0 h.g1.c87 (neg2 b7) (neg2 b33) (neg2 b36)
  exact u5x5 (d8416 v h) (neg2 b275) b542 b1 b540 (neg2 b84)

theorem d12867 (v : Nat → Prop) (h : Inputs v) : v 576 ∨ v 476 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b576 : ¬ v 576 := fun z => rejected (Or.inl z)
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inl z))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b17 : ¬ v 17 := u7x0 (d12863 v h) b476 (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b20 : ¬ v 20 := u6x0 (d12640 v h) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b2 : ¬ v 2 := u7x1 (d12792 v h) (neg2 b36) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b138 : v 138 := u4x1 (d11432 v h) b2 (neg2 b84) b136
  have b373 : ¬ v 373 := u3x0 h.g23.c2049 (neg2 b60) b2
  have b509 : v 509 := u6x0 (d12852 v h) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b477 : v 477 := u7x0 (d10375 v h) b476 b475 (neg2 b509) b208 b207 b206
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b7 : v 7 := u11x0 (d12850 v h) b17 (neg2 b293) b373 (neg2 b138) b2 b298 b20 (neg2 b93) b294 (neg2 b84)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b540 : ¬ v 540 := u3x0 h.g31.c2680 (neg2 b60) b2
  have b578 : v 578 := u6x3 (d10201 v h) (neg2 b293) b20 b576 b575 (neg2 b93)
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b323 : ¬ v 323 := u3x1 h.g35.c3074 (neg2 b578) b17
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b444 : ¬ v 444 := u8x0 (d12865 v h) b576 b476 (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b19 : v 19 := u9x8 (d5984 v h) b20 b475 (neg2 b93) b576 b444 b476 b443 b575
  have b23 : v 23 := u5x0 (d10348 v h) (neg2 b359) b445 b443 b444
  have b542 : ¬ v 542 := u5x0 (d9176 v h) (neg2 b359) (neg2 b23) (neg2 b19) (neg2 b335)
  have b34 : ¬ v 34 := u22x0 (d12866 v h) b542 (neg2 b23) (neg2 b19) b444 b375 b576 b192 (neg2 b7) (neg2 b477) b476 (neg2 b509) b475 b540 b373 (neg2 b36) b20 (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b75) (neg2 b84)
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b614 : v 614 := u5x0 (d12729 v h) b612 (neg2 b477) (neg2 b509) (neg2 b102)
  have b62 : ¬ v 62 := u12x2 (d12731 v h) b476 b612 b475 b443 b575 (neg2 b509) b207 b20 (neg2 b93) (neg2 b102) b206
  have b378 : ¬ v 378 := u10x2 (d12786 v h) b576 b444 (neg2 b614) (neg2 b293) b476 (neg2 b509) b475 b20 (neg2 b93)
  exact u2x2 h.g27.c2401 b378 b62

theorem d12868 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ v 411 ∨ v 413 ∨ ¬ v 576 ∨ ¬ v 138 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inl z))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b576 : v 576 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b414 : ¬ v 414 := u3x1 (d10453 v h) (neg2 b444) (neg2 b138)
  exact u6x6 (d12763 v h) (neg2 b576) b411 b413 (neg2 b444) b414 (neg2 b6)

theorem d12869 (v : Nat → Prop) (h : Inputs v) : v 374 ∨ ¬ v 34 ∨ v 476 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b374 : ¬ v 374 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b17 : ¬ v 17 := u7x0 (d12863 v h) b476 (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b20 : ¬ v 20 := u6x0 (d12640 v h) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b509 : v 509 := u6x0 (d12852 v h) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b2 : ¬ v 2 := u7x1 (d12792 v h) (neg2 b36) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b138 : v 138 := u4x1 (d11432 v h) b2 (neg2 b84) b136
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b477 : v 477 := u7x0 (d10375 v h) b476 b475 (neg2 b509) b208 b207 b206
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b576 : v 576 := u7x0 (d12867 v h) b476 (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b100 : ¬ v 100 := u5x0 (d10322 v h) b20 b208 b207 b206
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b373 : ¬ v 373 := u3x0 h.g23.c2049 (neg2 b60) b2
  have b7 : v 7 := u11x0 (d12850 v h) b17 (neg2 b293) b373 (neg2 b138) b2 b298 b20 (neg2 b93) b294 (neg2 b84)
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b79 : ¬ v 79 := u2x1 h.g35.c3057 (neg2 b576)
  have b8 : ¬ v 8 := u11x2 (d12697 v h) b79 (neg2 b7) b192 b184 b179 b182 (neg2 b36) b194 (neg2 b60) b177
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b62 : ¬ v 62 := u3x1 h.g35.c3061 (neg2 b576) b20
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b444 : ¬ v 444 := u5x0 (d12868 v h) b411 b413 (neg2 b576) (neg2 b138)
  have b323 : ¬ v 323 := u4x1 (d10440 v h) b17 b445 b444
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b91 : ¬ v 91 := u3x1 h.g9.c768 (neg2 b138) b2
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b33 : v 33 := u12x2 (d12861 v h) b375 b374 (neg2 b34) (neg2 b576) (neg2 b7) b123 b373 (neg2 b36) (neg2 b18) b124 (neg2 b75)
  have b82 : ¬ v 82 := u4x0 (d10296 v h) b374 b375 b373
  have b78 : ¬ v 78 := u4x0 (d10298 v h) b374 b375 b373
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b143 : v 143 := u6x3 (d9808 v h) b78 (neg2 b57) b144 b2 b142
  have b89 : v 89 := u6x0 (d10028 v h) b298 b295 (neg2 b293) b297 b294
  have b13 : v 13 := u2x1 h.g9.c790 (neg2 b143)
  have b41 : v 41 := u3x2 h.g7.c627 (neg2 b69) (neg2 b89)
  have b39 : ¬ v 39 := u4x3 h.g1.c105 (neg2 b7) (neg2 b13) (neg2 b36)
  have b42 : ¬ v 42 := u4x3 h.g6.c505 (neg2 b33) (neg2 b34) (neg2 b41)
  have b44 : ¬ v 44 := u4x3 h.g6.c507 (neg2 b33) (neg2 b36) (neg2 b41)
  have b193 : ¬ v 193 := u2x0 h.g11.c970 b39
  have b560 : ¬ v 560 := u3x0 h.g33.c2885 (neg2 b60) b42
  have b559 : ¬ v 559 := u3x0 h.g33.c2878 (neg2 b378) b44
  have b35 : v 35 := u6x4 (d9844 v h) b79 (neg2 b75) b193 b194 b192
  have b43 : v 43 := u5x0 (d10171 v h) (neg2 b335) (neg2 b89) b559 b560
  exact u4x4 h.g6.c506 (neg2 b33) (neg2 b35) (neg2 b41) (neg2 b43)

theorem d12870 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 476 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inl z))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b20 : ¬ v 20 := u6x0 (d12640 v h) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b509 : v 509 := u6x0 (d12852 v h) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b2 : ¬ v 2 := u7x1 (d12792 v h) (neg2 b36) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b138 : v 138 := u4x1 (d11432 v h) b2 (neg2 b84) b136
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b477 : v 477 := u7x0 (d10375 v h) b476 b475 (neg2 b509) b208 b207 b206
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b17 : ¬ v 17 := u7x0 (d12863 v h) b476 (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b576 : v 576 := u7x0 (d12867 v h) b476 (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b100 : ¬ v 100 := u5x0 (d10322 v h) b20 b208 b207 b206
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b373 : ¬ v 373 := u3x0 h.g23.c2049 (neg2 b60) b2
  have b7 : v 7 := u11x0 (d12850 v h) b17 (neg2 b293) b373 (neg2 b138) b2 b298 b20 (neg2 b93) b294 (neg2 b84)
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b79 : ¬ v 79 := u2x1 h.g35.c3057 (neg2 b576)
  have b8 : ¬ v 8 := u11x2 (d12697 v h) b79 (neg2 b7) b192 b184 b179 b182 (neg2 b36) b194 (neg2 b60) b177
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b62 : ¬ v 62 := u3x1 h.g35.c3061 (neg2 b576) b20
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b444 : ¬ v 444 := u5x0 (d12868 v h) b411 b413 (neg2 b576) (neg2 b138)
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b540 : ¬ v 540 := u3x0 h.g31.c2680 (neg2 b60) b2
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b374 : v 374 := u8x0 (d12869 v h) (neg2 b34) b476 (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b9 : v 9 := u3x2 h.g23.c2060 (neg2 b374) (neg2 b299)
  have b33 : v 33 := u3x2 h.g29.c2561 (neg2 b509) (neg2 b275)
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  have b28 : ¬ v 28 := u4x2 h.g0.c75 (neg2 b7) (neg2 b9) (neg2 b29)
  have b1 : ¬ v 1 := u4x0 h.g1.c87 (neg2 b7) (neg2 b33) (neg2 b36)
  have b26 : ¬ v 26 := u4x1 h.g5.c421 (neg2 b25) (neg2 b33) (neg2 b34)
  have b607 : ¬ v 607 := u3x0 h.g38.c3390 (neg2 b378) b28
  have b542 : v 542 := u5x1 (d8416 v h) (neg2 b275) b1 b540 (neg2 b84)
  have b608 : ¬ v 608 := u3x0 h.g38.c3397 (neg2 b60) b26
  have b5 : v 5 := u3x2 h.g31.c2697 (neg2 b542) (neg2 b335)
  have b27 : v 27 := u8x1 (d12010 v h) (neg2 b335) b476 b608 b475 b607 b28 (neg2 b101)
  exact u4x4 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b27) (neg2 b29)

theorem d12871 (v : Nat → Prop) (h : Inputs v) : v 476 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b476 : ¬ v 476 := fun z => rejected (Or.inl z)
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b509 : v 509 := u6x0 (d12852 v h) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b20 : ¬ v 20 := u6x0 (d12640 v h) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b2 : ¬ v 2 := u7x1 (d12792 v h) (neg2 b36) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b138 : v 138 := u4x1 (d11432 v h) b2 (neg2 b84) b136
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b333 : ¬ v 333 := u3x0 (d11516 v h) (neg2 b6) (neg2 b138)
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b373 : ¬ v 373 := u3x0 h.g23.c2049 (neg2 b60) b2
  have b100 : ¬ v 100 := u5x0 (d10322 v h) b20 b208 b207 b206
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b331 : ¬ v 331 := u2x0 h.g19.c1722 (neg2 b60)
  have b330 : ¬ v 330 := u2x0 h.g19.c1708 (neg2 b60)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b477 : v 477 := u7x0 (d10375 v h) b476 b475 (neg2 b509) b208 b207 b206
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b17 : ¬ v 17 := u7x0 (d12863 v h) b476 (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b7 : v 7 := u11x0 (d12850 v h) b17 (neg2 b293) b373 (neg2 b138) b2 b298 b20 (neg2 b93) b294 (neg2 b84)
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b576 : v 576 := u7x0 (d12867 v h) b476 (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b79 : ¬ v 79 := u2x1 h.g35.c3057 (neg2 b576)
  have b59 : ¬ v 59 := u3x1 h.g35.c3058 (neg2 b576) b17
  have b62 : ¬ v 62 := u3x1 h.g35.c3061 (neg2 b576) b20
  have b8 : ¬ v 8 := u11x2 (d12697 v h) b79 (neg2 b7) b192 b184 b179 b182 (neg2 b36) b194 (neg2 b60) b177
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b444 : ¬ v 444 := u5x0 (d12868 v h) b411 b413 (neg2 b576) (neg2 b138)
  have b323 : ¬ v 323 := u4x1 (d10440 v h) b17 b445 b444
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b402 : ¬ v 402 := u2x0 h.g24.c2123 b323
  have b34 : ¬ v 34 := u7x0 (d12870 v h) b476 (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b614 : v 614 := u5x0 (d12729 v h) b612 (neg2 b477) (neg2 b509) (neg2 b102)
  have b329 : ¬ v 329 := u7x4 (d10073 v h) (neg2 b84) b2 b334 b331 b333 b330
  have b35 : v 35 := u3x2 h.g39.c3455 (neg2 b614) (neg2 b335)
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b78 : ¬ v 78 := u3x0 (d8262 v h) b414 b413
  have b157 : v 157 := u10x2 (d12319 v h) b78 (neg2 b7) b144 b2 b34 (neg2 b36) b159 (neg2 b60) b142
  have b38 : v 38 := u2x1 h.g9.c829 (neg2 b157)
  have b85 : v 85 := u2x1 h.g9.c827 (neg2 b157)
  have b11 : ¬ v 11 := u4x1 h.g1.c104 (neg2 b7) (neg2 b36) (neg2 b38)
  have b12 : ¬ v 12 := u4x1 h.g2.c240 (neg2 b6) (neg2 b35) (neg2 b38)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b64 : ¬ v 64 := u5x0 (d10419 v h) b12 b414 b413 b411
  have b33 : ¬ v 33 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b35)
  have b380 : v 380 := u2x0 h.g30.c2653 b64
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b401 : v 401 := u5x3 (d9722 v h) b59 (neg2 b380) b11 b402
  exact u2x2 h.g24.c2120 (neg2 b401) b275

theorem d12874 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 34 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b331 : ¬ v 331 := u2x0 h.g19.c1722 (neg2 b60)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b20 : ¬ v 20 := u6x0 (d12640 v h) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b2 : ¬ v 2 := u7x1 (d12792 v h) (neg2 b36) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b138 : v 138 := u4x1 (d11432 v h) b2 (neg2 b84) b136
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b333 : ¬ v 333 := u3x0 (d11516 v h) (neg2 b6) (neg2 b138)
  have b330 : ¬ v 330 := u2x0 h.g19.c1708 (neg2 b60)
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b329 : ¬ v 329 := u7x4 (d10073 v h) (neg2 b84) b2 b334 b331 b333 b330
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b509 : v 509 := u6x0 (d12852 v h) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b281 : ¬ v 281 := u3x1 h.g29.c2562 (neg2 b509) b34
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b476 : v 476 := u6x0 (d12871 v h) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b21 : ¬ v 21 := u4x1 h.g3.c318 (neg2 b18) (neg2 b26) (neg2 b29)
  have b445 : ¬ v 445 := u3x0 h.g26.c2312 (neg2 b299) b21
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b72 : v 72 := u2x0 h.g8.c729 (neg2 b60)
  have b25 : ¬ v 25 := u4x2 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b26)
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b32 : ¬ v 32 := u4x3 h.g3.c321 (neg2 b18) (neg2 b24) (neg2 b26)
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b411 : ¬ v 411 := u4x0 (d12819 v h) (neg2 b382) (neg2 b24) (neg2 b17)
  have b443 : ¬ v 443 := u3x1 (d10454 v h) b411 (neg2 b138)
  have b8 : v 8 := u5x1 (d10422 v h) (neg2 b62) b414 b413 b411
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b347 : ¬ v 347 := u5x1 (d10345 v h) b21 b445 b443 b444
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b514 : ¬ v 514 := u2x0 h.g29.c2583 b347
  have b518 : ¬ v 518 := u2x0 h.g30.c2594 b347
  have b614 : ¬ v 614 := u3x0 h.g39.c3455 (neg2 b335) b35
  have b37 : v 37 := u5x0 (d10275 v h) (neg2 b299) b614 b612 (neg2 b102)
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b10 : ¬ v 10 := u4x1 h.g2.c243 (neg2 b8) (neg2 b36) (neg2 b37)
  have b40 : v 40 := u3x2 h.g29.c2567 (neg2 b509) (neg2 b317)
  have b63 : ¬ v 63 := u5x0 (d10426 v h) b10 b414 b413 b411
  have b33 : ¬ v 33 := u4x2 h.g4.c343 (neg2 b17) (neg2 b24) (neg2 b40)
  have b16 : ¬ v 16 := u4x1 h.g3.c246 (neg2 b8) (neg2 b36) (neg2 b40)
  have b81 : ¬ v 81 := u8x7 (d4189 v h) b63 b518 b34 (neg2 b18) b514 b33 (neg2 b17)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  exact u6x6 (d9884 v h) b81 (neg2 b72) b254 b10 b252 b253

theorem d12875 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 21 ∨ v 576 ∨ v 444 ∨ ¬ v 26 ∨ ¬ v 509 ∨ v 540 ∨ v 373 ∨ v 189 ∨ ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 74 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b445 : ¬ v 445 := u3x0 h.g26.c2312 (neg2 b299) b21
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b323 : ¬ v 323 := u4x1 (d10440 v h) b17 b445 b444
  have b578 : v 578 := u6x3 (d10206 v h) b21 (neg2 b299) b576 b575 (neg2 b93)
  have b23 : v 23 := u8x5 (d12128 v h) (neg2 b299) b576 b444 b575 b443 b21 (neg2 b93)
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b19 : v 19 := u3x2 h.g35.c3076 (neg2 b578) (neg2 b335)
  have b31 : ¬ v 31 := u4x3 h.g3.c320 (neg2 b18) (neg2 b23) (neg2 b26)
  have b542 : ¬ v 542 := u5x0 (d9176 v h) (neg2 b359) (neg2 b23) (neg2 b19) (neg2 b335)
  have b27 : ¬ v 27 := u4x3 h.g3.c316 (neg2 b18) (neg2 b19) (neg2 b26)
  have b188 : ¬ v 188 := u2x0 h.g11.c956 b31
  have b79 : v 79 := u6x0 (d9841 v h) (neg2 b74) b189 b188 b187 b27
  have b539 : ¬ v 539 := u2x0 h.g30.c2665 (neg2 b79)
  have b374 : v 374 := u4x1 (d10299 v h) (neg2 b79) b375 b373
  have b305 : v 305 := u5x0 (d10127 v h) b542 b540 b539 (neg2 b84)
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b38 : v 38 := u3x2 h.g29.c2565 (neg2 b509) (neg2 b305)
  have b11 : v 11 := u3x2 h.g23.c2061 (neg2 b374) (neg2 b305)
  have b33 : v 33 := u3x2 h.g29.c2561 (neg2 b509) (neg2 b275)
  have b1 : v 1 := u5x2 (d8416 v h) (neg2 b275) b542 b540 (neg2 b84)
  exact u4x4 h.g1.c89 (neg2 b1) (neg2 b11) (neg2 b33) (neg2 b38)

theorem d12876 (v : Nat → Prop) (h : Inputs v) : ¬ v 93 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b20 : ¬ v 20 := u6x0 (d12640 v h) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b100 : ¬ v 100 := u5x0 (d10322 v h) b20 b208 b207 b206
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b2 : ¬ v 2 := u7x1 (d12792 v h) (neg2 b36) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b138 : v 138 := u4x1 (d11432 v h) b2 (neg2 b84) b136
  have b91 : ¬ v 91 := u3x1 h.g9.c768 (neg2 b138) b2
  have b373 : ¬ v 373 := u3x0 h.g23.c2049 (neg2 b60) b2
  have b540 : ¬ v 540 := u3x0 h.g31.c2680 (neg2 b60) b2
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b509 : v 509 := u6x0 (d12852 v h) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b476 : v 476 := u6x0 (d12871 v h) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b21 : ¬ v 21 := u4x1 h.g3.c318 (neg2 b18) (neg2 b26) (neg2 b29)
  have b17 : v 17 := u13x0 (d12875 v h) b21 b576 b444 (neg2 b26) (neg2 b509) b540 b373 b189 (neg2 b93) (neg2 b18) (neg2 b74) (neg2 b69)
  have b25 : ¬ v 25 := u4x2 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b26)
  have b34 : v 34 := u7x1 (d12874 v h) (neg2 b17) (neg2 b93) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b607 : ¬ v 607 := u2x0 (d8418 v h) b25
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b28 : ¬ v 28 := u4x1 h.g5.c429 (neg2 b26) (neg2 b34) (neg2 b36)
  have b33 : ¬ v 33 := u4x2 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b34)
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b608 : ¬ v 608 := u3x0 h.g38.c3399 (neg2 b62) b28
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b40 : ¬ v 40 := u4x3 h.g4.c349 (neg2 b18) (neg2 b24) (neg2 b34)
  have b317 : ¬ v 317 := u3x1 h.g29.c2567 (neg2 b509) b40
  have b610 : v 610 := u5x1 (d10263 v h) b317 b608 (neg2 b101) b607
  have b323 : ¬ v 323 := u3x1 h.g38.c3412 (neg2 b610) b25
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b58 : ¬ v 58 := u3x0 (d9261 v h) b375 b374
  have b30 : ¬ v 30 := u9x1 (d12817 v h) (neg2 b34) b58 (neg2 b17) (neg2 b26) b123 (neg2 b18) b124 (neg2 b75)
  have b117 : v 117 := u6x3 (d9793 v h) b58 (neg2 b74) b119 b25 b118
  exact u2x2 h.g7.c677 (neg2 b117) b30

theorem d12877 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ v 20 ∨ v 7 ∨ v 373 ∨ ¬ v 172 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b62 : ¬ v 62 := u3x1 h.g26.c2303 (neg2 b444) b20
  have b378 : ¬ v 378 := u6x3 (d12653 v h) (neg2 b444) b373 (neg2 b172) b7 (neg2 b69)
  exact u2x2 h.g27.c2401 b378 b62

theorem d12878 (v : Nat → Prop) (h : Inputs v) : v 475 ∨ ¬ v 374 ∨ ¬ v 378 ∨ v 91 ∨ v 477 ∨ v 444 ∨ ¬ v 36 ∨ v 33 ∨ ¬ v 34 ∨ v 7 ∨ v 476 ∨ ¬ v 3 ∨ v 19 ∨ ¬ v 6 ∨ ¬ v 86 ∨ ¬ v 2 ∨ v 1 ∨ v 59 ∨ v 198 ∨ ¬ v 18 ∨ v 124 ∨ ¬ v 60 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b475 : ¬ v 475 := fun z => rejected (Or.inl z)
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b20 : ¬ v 20 := u4x1 h.g4.c345 (neg2 b18) (neg2 b34) (neg2 b36)
  have b547 : ¬ v 547 := u3x0 h.g31.c2755 (neg2 b378) b20
  have b603 : ¬ v 603 := u3x0 h.g38.c3349 (neg2 b378) b20
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b128 : ¬ v 128 := u2x0 h.g8.c706 b91
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b76 : v 76 := u2x0 h.g14.c1281 (neg2 b60)
  have b540 : v 540 := u7x4 (d12362 v h) (neg2 b374) b1 b475 b7 b476 (neg2 b84)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b548 : v 548 := u9x0 (d6282 v h) b444 b475 (neg2 b86) b547 b443 b20 b476 b19
  have b64 : v 64 := u2x1 h.g31.c2677 (neg2 b540)
  have b58 : ¬ v 58 := u2x1 h.g31.c2678 (neg2 b540)
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b606 : ¬ v 606 := u3x0 h.g38.c3374 (neg2 b341) b20
  have b598 : ¬ v 598 := u3x0 h.g37.c3292 (neg2 b341) b7
  have b445 : v 445 := u5x2 (d10346 v h) (neg2 b341) b20 b443 b444
  have b79 : ¬ v 79 := u2x1 h.g32.c2760 (neg2 b548)
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b393 : v 393 := u5x2 (d9718 v h) b59 (neg2 b378) b394 b7
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b44 : v 44 := u2x1 h.g23.c2100 (neg2 b393)
  have b22 : ¬ v 22 := u4x1 h.g4.c347 (neg2 b18) (neg2 b34) (neg2 b38)
  have b11 : ¬ v 11 := u4x1 h.g1.c95 (neg2 b2) (neg2 b34) (neg2 b38)
  have b46 : ¬ v 46 := u4x3 h.g6.c524 (neg2 b36) (neg2 b38) (neg2 b44)
  have b604 : ¬ v 604 := u3x0 h.g38.c3360 (neg2 b64) b22
  have b596 : ¬ v 596 := u3x0 h.g37.c3278 (neg2 b64) b11
  have b127 : ¬ v 127 := u2x0 h.g8.c705 b46
  have b197 : ¬ v 197 := u2x0 h.g11.c981 b46
  have b100 : ¬ v 100 := u6x2 (d10261 v h) b19 (neg2 b287) b604 b603 b606
  have b98 : ¬ v 98 := u5x2 (d10485 v h) (neg2 b275) b1 b596 b598
  have b199 : ¬ v 199 := u2x0 h.g11.c985 b100
  have b129 : ¬ v 129 := u2x0 h.g8.c709 b98
  have b43 : v 43 := u6x5 (d9848 v h) b79 (neg2 b76) b198 b199 b197
  have b41 : v 41 := u6x5 (d9800 v h) b58 (neg2 b76) b127 b128 b129
  exact u4x4 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b41) (neg2 b43)

theorem d12879 (v : Nat → Prop) (h : Inputs v) : ¬ v 475 ∨ v 443 ∨ ¬ v 94 ∨ v 444 ∨ v 340 ∨ v 292 ∨ ¬ v 3 ∨ v 19 ∨ ¬ v 6 ∨ ¬ v 86 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b475 : v 475 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inl z))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b336 : ¬ v 336 := u2x0 h.g20.c1753 (neg2 b60)
  have b288 : ¬ v 288 := u2x0 h.g16.c1381 (neg2 b60)
  have b25 : v 25 := u2x0 (d8420 v h) (neg2 b475)
  have b82 : ¬ v 82 := u2x1 h.g27.c2416 (neg2 b475)
  have b83 : ¬ v 83 := u2x1 h.g27.c2417 (neg2 b475)
  have b27 : ¬ v 27 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b25)
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  exact u12x12 (d6284 v h) (neg2 b94) b292 b340 b444 b336 b288 b289 b337 (neg2 b86) b443 b19 b27

theorem d12880 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ ¬ v 208 ∨ v 477 ∨ v 444 ∨ ¬ v 36 ∨ v 340 ∨ v 292 ∨ v 33 ∨ ¬ v 34 ∨ v 7 ∨ v 476 ∨ ¬ v 3 ∨ v 19 ∨ ¬ v 6 ∨ ¬ v 86 ∨ ¬ v 2 ∨ v 1 ∨ v 59 ∨ v 198 ∨ ¬ v 18 ∨ v 124 ∨ ¬ v 60 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))
  have b91 : ¬ v 91 := u3x1 h.g12.c1044 (neg2 b208) b7
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b20 : ¬ v 20 := u4x1 h.g4.c345 (neg2 b18) (neg2 b34) (neg2 b36)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b475 : ¬ v 475 := u11x0 (d12879 v h) b443 (neg2 b94) b444 b340 b292 (neg2 b3) b19 (neg2 b6) (neg2 b86) (neg2 b60)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b374 : ¬ v 374 := u23x1 (d12878 v h) b475 (neg2 b378) b91 b477 b444 (neg2 b36) b33 (neg2 b34) b7 b476 (neg2 b3) b19 (neg2 b6) (neg2 b86) (neg2 b2) b1 b59 b198 (neg2 b18) b124 (neg2 b60) (neg2 b84)
  have b375 : ¬ v 375 := u3x0 h.g23.c2067 (neg2 b341) b7
  exact u5x5 (d10305 v h) b7 (neg2 b378) b374 b375 b373

theorem d12881 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ v 477 ∨ ¬ v 36 ∨ v 340 ∨ v 292 ∨ ¬ v 34 ∨ v 7 ∨ v 476 ∨ ¬ v 6 ∨ ¬ v 2 ∨ ¬ v 137 ∨ v 1 ∨ v 59 ∨ ¬ v 172 ∨ v 198 ∨ ¬ v 18 ∨ v 124 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b20 : ¬ v 20 := u4x1 h.g4.c345 (neg2 b18) (neg2 b34) (neg2 b36)
  have b444 : ¬ v 444 := u6x0 (d12877 v h) b20 b7 b373 (neg2 b172) (neg2 b69)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b33 : ¬ v 33 := u4x2 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b34)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b91 : ¬ v 91 := u3x1 h.g12.c1044 (neg2 b208) b7
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b378 : ¬ v 378 := u23x0 (d12880 v h) (neg2 b208) b477 b444 (neg2 b36) b340 b292 b33 (neg2 b34) b7 b476 (neg2 b3) b19 (neg2 b6) (neg2 b86) (neg2 b2) b1 b59 b198 (neg2 b18) b124 (neg2 b60) (neg2 b84)
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b80 : ¬ v 80 := u2x1 h.g27.c2405 b378
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b475 : ¬ v 475 := u2x0 h.g27.c2410 b378
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b374 : ¬ v 374 := u7x0 (d12362 v h) b1 b475 b7 b540 b476 (neg2 b84)
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b375 : ¬ v 375 := u3x0 h.g23.c2067 (neg2 b341) b7
  have b542 : ¬ v 542 := u3x0 h.g31.c2698 (neg2 b341) b7
  have b22 : ¬ v 22 := u4x1 h.g4.c347 (neg2 b18) (neg2 b34) (neg2 b38)
  have b305 : v 305 := u5x0 (d10127 v h) b542 b540 b539 (neg2 b84)
  have b445 : ¬ v 445 := u3x0 h.g26.c2313 (neg2 b305) b22
  have b443 : v 443 := u5x3 (d10346 v h) (neg2 b341) b20 b445 b444
  have b413 : ¬ v 413 := u4x2 h.g41.c3720 (neg2 b137) (neg2 b172) (neg2 b443)
  have b21 : v 21 := u11x1 (d11718 v h) (neg2 b443) (neg2 b3) (neg2 b6) (neg2 b2) (neg2 b18) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b172) (neg2 b73)
  have b411 : v 411 := u5x1 (d10503 v h) b413 (neg2 b443) (neg2 b137) (neg2 b172)
  have b376 : v 376 := u2x1 h.g24.c2158 (neg2 b411)
  have b381 : ¬ v 381 := u7x0 (d11622 v h) (neg2 b376) b373 b374 b375 (neg2 b443) (neg2 b2)
  have b24 : ¬ v 24 := u4x2 (d10459 v h) b381 (neg2 b21) (neg2 b172)
  have b13 : v 13 := u9x3 (d11632 v h) b374 b375 b381 (neg2 b443) (neg2 b69) (neg2 b137) (neg2 b17) (neg2 b18)
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  have b223 : v 223 := u6x3 (d9864 v h) b80 (neg2 b73) b224 b20 b222
  exact u2x2 h.g12.c1094 (neg2 b223) b23

theorem d12882 (v : Nat → Prop) (h : Inputs v) : v 475 ∨ ¬ v 374 ∨ ¬ v 378 ∨ v 477 ∨ ¬ v 36 ∨ ¬ v 34 ∨ v 509 ∨ v 7 ∨ v 476 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b475 : ¬ v 475 := fun z => rejected (Or.inl z)
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b93 : ¬ v 93 := u5x0 (d12876 v h) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b207 : ¬ v 207 := u5x0 (d4297 v h) (neg2 b2) (neg2 b18) (neg2 b84) (neg2 b86)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b198 : ¬ v 198 := u2x0 h.g11.c982 b93
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b1 : ¬ v 1 := u3x2 (d11147 v h) b173 (neg2 b69)
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b208 : ¬ v 208 := u19x0 (d12881 v h) b477 (neg2 b36) b340 b292 (neg2 b34) b7 b476 (neg2 b6) (neg2 b2) (neg2 b137) b1 b59 (neg2 b172) b198 (neg2 b18) b124 (neg2 b60) (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b20 : ¬ v 20 := u4x1 h.g4.c345 (neg2 b18) (neg2 b34) (neg2 b36)
  have b444 : ¬ v 444 := u6x0 (d12877 v h) b20 b7 b373 (neg2 b172) (neg2 b69)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b33 : ¬ v 33 := u4x2 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b34)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b540 : v 540 := u8x3 (d12363 v h) b1 b475 b7 b373 b476 (neg2 b378) (neg2 b84)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b91 : v 91 := u23x3 (d12878 v h) b475 (neg2 b374) (neg2 b378) b477 b444 (neg2 b36) b33 (neg2 b34) b7 b476 (neg2 b3) b19 (neg2 b6) (neg2 b86) (neg2 b2) b1 b59 b198 (neg2 b18) b124 (neg2 b60) (neg2 b84)
  have b614 : ¬ v 614 := u9x3 (d12646 v h) b475 b477 b476 b509 (neg2 b29) b207 b208 b206
  have b64 : v 64 := u2x1 h.g31.c2677 (neg2 b540)
  have b570 : ¬ v 570 := u3x0 h.g34.c2995 (neg2 b341) b7
  have b612 : v 612 := u5x3 (d10274 v h) (neg2 b275) b33 b614 (neg2 b102)
  have b568 : v 568 := u5x3 (d10480 v h) (neg2 b275) b1 b570 (neg2 b91)
  have b38 : v 38 := u3x2 h.g39.c3442 (neg2 b612) (neg2 b64)
  have b11 : v 11 := u3x2 h.g34.c2981 (neg2 b568) (neg2 b64)
  exact u4x4 h.g1.c95 (neg2 b2) (neg2 b11) (neg2 b34) (neg2 b38)

theorem d12883 (v : Nat → Prop) (h : Inputs v) : ¬ v 475 ∨ v 443 ∨ v 444 ∨ v 20 ∨ v 340 ∨ v 292 ∨ v 7 ∨ ¬ v 3 ∨ v 19 ∨ ¬ v 6 ∨ ¬ v 86 ∨ ¬ v 2 ∨ ¬ v 18 ∨ ¬ v 60 ∨ v 212 := by
  apply Classical.byContradiction
  intro rejected
  have b475 : v 475 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b80 : ¬ v 80 := u2x1 h.g27.c2414 (neg2 b475)
  have b94 : ¬ v 94 := u11x2 (d12879 v h) (neg2 b475) b443 b444 b340 b292 (neg2 b3) b19 (neg2 b6) (neg2 b86) (neg2 b60)
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b223 : ¬ v 223 := u2x0 h.g12.c1092 b94
  have b214 : v 214 := u6x5 (d9856 v h) b80 (neg2 b57) b7 b213 b212
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  exact u4x4 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18) (neg2 b24)

theorem d12884 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ v 477 ∨ ¬ v 36 ∨ ¬ v 34 ∨ v 509 ∨ v 7 ∨ v 476 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b93 : ¬ v 93 := u5x0 (d12876 v h) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b20 : ¬ v 20 := u4x1 h.g4.c345 (neg2 b18) (neg2 b34) (neg2 b36)
  have b444 : ¬ v 444 := u6x0 (d12877 v h) b20 b7 b373 (neg2 b172) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b475 : ¬ v 475 := u15x0 (d12883 v h) b443 b444 b20 b340 b292 b7 (neg2 b3) b19 (neg2 b6) (neg2 b86) (neg2 b2) (neg2 b18) (neg2 b60) b212
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b374 : ¬ v 374 := u13x1 (d12882 v h) b475 (neg2 b378) b477 (neg2 b36) (neg2 b34) b509 b7 b476 (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b375 : ¬ v 375 := u3x0 h.g23.c2067 (neg2 b341) b7
  exact u5x5 (d10305 v h) b7 (neg2 b378) b374 b375 b373

theorem d12885 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ ¬ v 36 ∨ ¬ v 34 ∨ v 509 ∨ v 7 ∨ v 476 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b93 : ¬ v 93 := u5x0 (d12876 v h) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b20 : ¬ v 20 := u4x1 h.g4.c345 (neg2 b18) (neg2 b34) (neg2 b36)
  have b444 : ¬ v 444 := u6x0 (d12877 v h) b20 b7 b373 (neg2 b172) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b33 : ¬ v 33 := u4x2 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b34)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b88 : ¬ v 88 := u5x0 (d5685 v h) (neg2 b137) (neg2 b172) (neg2 b5) (neg2 b2)
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b207 : ¬ v 207 := u5x0 (d4297 v h) (neg2 b2) (neg2 b18) (neg2 b84) (neg2 b86)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b1 : ¬ v 1 := u3x2 (d11147 v h) b173 (neg2 b69)
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b198 : ¬ v 198 := u2x0 h.g11.c982 b93
  have b193 : ¬ v 193 := u2x0 h.g11.c968 b93
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b348 : ¬ v 348 := u2x0 h.g21.c1843 (neg2 b60)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b208 : ¬ v 208 := u19x0 (d12881 v h) b477 (neg2 b36) b340 b292 (neg2 b34) b7 b476 (neg2 b6) (neg2 b2) (neg2 b137) b1 b59 (neg2 b172) b198 (neg2 b18) b124 (neg2 b60) (neg2 b69)
  have b378 : ¬ v 378 := u11x0 (d12884 v h) b477 (neg2 b36) (neg2 b34) b509 b7 b476 (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b79 : ¬ v 79 := u2x1 h.g27.c2404 b378
  have b81 : ¬ v 81 := u2x1 h.g27.c2406 b378
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b475 : ¬ v 475 := u2x0 h.g27.c2410 b378
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b192 : v 192 := u6x5 (d9844 v h) b79 (neg2 b75) b193 b194 b35
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b508 : ¬ v 508 := u6x2 (d10511 v h) b476 b475 b208 b207 b206
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b374 : ¬ v 374 := u7x0 (d12362 v h) b1 b475 b7 b540 b476 (neg2 b84)
  have b38 : v 38 := u2x1 h.g11.c967 (neg2 b192)
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b375 : ¬ v 375 := u3x0 h.g23.c2067 (neg2 b341) b7
  have b542 : ¬ v 542 := u3x0 h.g31.c2698 (neg2 b341) b7
  have b22 : ¬ v 22 := u4x1 h.g4.c347 (neg2 b18) (neg2 b34) (neg2 b38)
  have b305 : v 305 := u5x0 (d10127 v h) b542 b540 b539 (neg2 b84)
  have b445 : ¬ v 445 := u3x0 h.g26.c2313 (neg2 b305) b22
  have b443 : v 443 := u5x3 (d10346 v h) (neg2 b341) b20 b445 b444
  have b413 : ¬ v 413 := u4x2 h.g41.c3720 (neg2 b137) (neg2 b172) (neg2 b443)
  have b21 : v 21 := u11x1 (d11718 v h) (neg2 b443) (neg2 b3) (neg2 b6) (neg2 b2) (neg2 b18) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b172) (neg2 b73)
  have b411 : v 411 := u5x1 (d10503 v h) b413 (neg2 b443) (neg2 b137) (neg2 b172)
  have b37 : ¬ v 37 := u4x3 h.g4.c346 (neg2 b18) (neg2 b21) (neg2 b34)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b376 : v 376 := u2x1 h.g24.c2158 (neg2 b411)
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b351 : v 351 := u7x5 (d10095 v h) b10 (neg2 b85) b352 (neg2 b347) b349 b348
  have b381 : ¬ v 381 := u7x0 (d11622 v h) (neg2 b376) b373 b374 b375 (neg2 b443) (neg2 b2)
  have b95 : ¬ v 95 := u3x1 h.g21.c1876 (neg2 b351) b37
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  exact u12x12 (d4296 v h) b95 (neg2 b6) (neg2 b3) b252 (neg2 b5) b247 (neg2 b2) (neg2 b18) (neg2 b17) b257 b81 (neg2 b65)

theorem d12886 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ v 445 ∨ v 444 ∨ v 20 ∨ v 340 ∨ v 292 ∨ v 507 ∨ v 35 ∨ v 509 ∨ v 7 ∨ v 476 ∨ ¬ v 3 ∨ v 19 ∨ ¬ v 6 ∨ v 373 ∨ ¬ v 86 ∨ ¬ v 2 ∨ v 1 ∨ ¬ v 18 ∨ ¬ v 60 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b445 : ¬ v 445 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b547 : ¬ v 547 := u3x0 h.g31.c2755 (neg2 b378) b20
  have b475 : ¬ v 475 := u15x0 (d12883 v h) b443 b444 b20 b340 b292 b7 (neg2 b3) b19 (neg2 b6) (neg2 b86) (neg2 b2) (neg2 b18) (neg2 b60) b212
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b548 : v 548 := u9x0 (d6282 v h) b444 b475 (neg2 b86) b547 b443 b20 b476 b19
  have b540 : v 540 := u8x3 (d12363 v h) b1 b475 b7 b373 b476 (neg2 b378) (neg2 b84)
  have b508 : v 508 := u5x3 (d10121 v h) b35 (neg2 b335) b509 b507
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b9 : v 9 := u3x2 h.g31.c2683 (neg2 b540) (neg2 b63)
  have b21 : v 21 := u3x2 h.g32.c2765 (neg2 b548) (neg2 b63)
  exact u4x4 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18) (neg2 b21)

theorem d12887 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 34 ∨ v 509 ∨ v 7 ∨ v 476 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b93 : ¬ v 93 := u5x0 (d12876 v h) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b33 : ¬ v 33 := u4x2 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b34)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b1 : ¬ v 1 := u3x2 (d11147 v h) b173 (neg2 b69)
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b193 : ¬ v 193 := u2x0 h.g11.c968 b93
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b20 : ¬ v 20 := u4x1 h.g4.c345 (neg2 b18) (neg2 b34) (neg2 b36)
  have b444 : ¬ v 444 := u6x0 (d12877 v h) b20 b7 b373 (neg2 b172) (neg2 b69)
  have b477 : v 477 := u10x0 (d12885 v h) (neg2 b36) (neg2 b34) b509 b7 b476 (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b374 : ¬ v 374 := u3x0 h.g23.c2059 (neg2 b293) b7
  have b378 : ¬ v 378 := u21x0 (d12886 v h) b445 b444 b20 b340 b292 b507 b35 b509 b7 b476 (neg2 b3) b19 (neg2 b6) b373 (neg2 b86) (neg2 b2) b1 (neg2 b18) (neg2 b60) (neg2 b84)
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b79 : ¬ v 79 := u2x1 h.g27.c2404 b378
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b192 : v 192 := u6x5 (d9844 v h) b79 (neg2 b75) b193 b194 b35
  have b542 : v 542 := u6x2 (d10128 v h) b7 (neg2 b293) b540 b539 (neg2 b84)
  have b38 : v 38 := u2x1 h.g11.c967 (neg2 b192)
  have b353 : v 353 := u2x1 h.g31.c2694 (neg2 b542)
  have b323 : ¬ v 323 := u3x1 h.g31.c2695 (neg2 b542) b1
  have b22 : ¬ v 22 := u4x1 h.g4.c347 (neg2 b18) (neg2 b34) (neg2 b38)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b443 : v 443 := u5x3 (d10347 v h) b22 (neg2 b353) b445 b444
  have b413 : ¬ v 413 := u4x2 h.g41.c3720 (neg2 b137) (neg2 b172) (neg2 b443)
  have b21 : v 21 := u11x1 (d11718 v h) (neg2 b443) (neg2 b3) (neg2 b6) (neg2 b2) (neg2 b18) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b172) (neg2 b73)
  have b411 : v 411 := u5x1 (d10503 v h) b413 (neg2 b443) (neg2 b137) (neg2 b172)
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b376 : v 376 := u2x1 h.g24.c2158 (neg2 b411)
  have b347 : ¬ v 347 := u3x1 h.g31.c2699 (neg2 b542) b9
  have b381 : ¬ v 381 := u7x0 (d11622 v h) (neg2 b376) b373 b374 b375 (neg2 b443) (neg2 b2)
  have b508 : v 508 := u4x2 (d10119 v h) b347 b509 b507
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b13 : v 13 := u9x3 (d11632 v h) b374 b375 b381 (neg2 b443) (neg2 b69) (neg2 b137) (neg2 b17) (neg2 b18)
  have b39 : v 39 := u3x2 h.g29.c2558 (neg2 b508) (neg2 b65)
  exact u4x4 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b34) (neg2 b39)

theorem d12888 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ v 36 ∨ ¬ v 34 ∨ v 7 ∨ v 227 ∨ ¬ v 3 ∨ v 252 ∨ ¬ v 6 ∨ v 373 ∨ ¬ v 2 ∨ ¬ v 172 ∨ ¬ v 18 ∨ v 229 ∨ ¬ v 75 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b227 : ¬ v 227 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b207 : ¬ v 207 := u5x0 (d4297 v h) (neg2 b2) (neg2 b18) (neg2 b84) (neg2 b86)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b378 : ¬ v 378 := u6x3 (d12653 v h) (neg2 b444) b373 (neg2 b172) b7 (neg2 b69)
  have b375 : ¬ v 375 := u4x2 h.g40.c3603 (neg2 b69) (neg2 b172) (neg2 b444)
  have b374 : ¬ v 374 := u4x2 h.g40.c3602 (neg2 b69) (neg2 b172) (neg2 b444)
  have b80 : ¬ v 80 := u2x1 h.g27.c2405 b378
  have b81 : ¬ v 81 := u2x1 h.g27.c2406 b378
  have b228 : v 228 := u6x5 (d9868 v h) b80 (neg2 b75) b36 b229 b227
  have b65 : ¬ v 65 := u12x11 (d4296 v h) b95 (neg2 b6) (neg2 b3) b252 (neg2 b5) b247 (neg2 b2) (neg2 b18) (neg2 b17) b257 b81
  have b39 : v 39 := u2x1 h.g12.c1108 (neg2 b228)
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  have b13 : ¬ v 13 := u4x1 h.g1.c96 (neg2 b2) (neg2 b34) (neg2 b39)
  exact u5x5 (d10302 v h) b13 (neg2 b381) b374 b375 b373

theorem d12889 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ v 20 ∨ ¬ v 34 ∨ v 509 ∨ v 7 ∨ v 476 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b93 : ¬ v 93 := u5x0 (d12876 v h) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b88 : ¬ v 88 := u5x0 (d5685 v h) (neg2 b137) (neg2 b172) (neg2 b5) (neg2 b2)
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b87 : ¬ v 87 := u5x0 (d6976 v h) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b18)
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b36 : ¬ v 36 := u9x0 (d12887 v h) (neg2 b34) b509 b7 b476 (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b444 : ¬ v 444 := u15x0 (d12888 v h) b36 (neg2 b34) b7 b227 (neg2 b3) b252 (neg2 b6) b373 (neg2 b2) (neg2 b172) (neg2 b18) b229 (neg2 b75) (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u5x0 (d4297 v h) (neg2 b2) (neg2 b18) (neg2 b84) (neg2 b86)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b258 : ¬ v 258 := u2x0 h.g14.c1230 b95
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b33 : ¬ v 33 := u4x2 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b34)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b1 : ¬ v 1 := u3x2 (d11147 v h) b173 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b445 : v 445 := u21x1 (d12886 v h) (neg2 b378) b444 b20 b340 b292 b507 b35 b509 b7 b476 (neg2 b3) b19 (neg2 b6) b373 (neg2 b86) (neg2 b2) b1 (neg2 b18) (neg2 b60) (neg2 b84)
  have b475 : ¬ v 475 := u15x0 (d12883 v h) b443 b444 b20 b340 b292 b7 (neg2 b3) b19 (neg2 b6) (neg2 b86) (neg2 b2) (neg2 b18) (neg2 b60) b212
  have b293 : ¬ v 293 := u3x1 h.g26.c2311 (neg2 b445) b20
  have b375 : ¬ v 375 := u4x2 h.g40.c3604 (neg2 b69) (neg2 b172) (neg2 b445)
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b374 : v 374 := u5x2 (d10305 v h) b7 (neg2 b378) b375 b373
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b614 : ¬ v 614 := u3x0 h.g39.c3456 (neg2 b341) b36
  have b508 : v 508 := u5x3 (d10124 v h) b36 (neg2 b341) b509 b507
  have b612 : v 612 := u5x3 (d10274 v h) (neg2 b275) b33 b614 (neg2 b102)
  exact u7x7 (d12527 v h) (neg2 b612) (neg2 b508) (neg2 b34) b248 (neg2 b2) b258 (neg2 b18)

theorem d12890 (v : Nat → Prop) (h : Inputs v) : v 378 ∨ v 95 ∨ v 36 ∨ ¬ v 34 ∨ v 509 ∨ v 7 ∨ v 476 ∨ v 227 ∨ ¬ v 3 ∨ v 252 ∨ ¬ v 17 ∨ v 257 ∨ ¬ v 6 ∨ v 373 ∨ ¬ v 5 ∨ ¬ v 2 ∨ v 1 ∨ ¬ v 18 ∨ v 229 ∨ ¬ v 75 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : ¬ v 378 := fun z => rejected (Or.inl z)
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b227 : ¬ v 227 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b257 : ¬ v 257 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b33 : ¬ v 33 := u4x2 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b34)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b80 : ¬ v 80 := u2x1 h.g27.c2405 b378
  have b81 : ¬ v 81 := u2x1 h.g27.c2406 b378
  have b475 : ¬ v 475 := u2x0 h.g27.c2410 b378
  have b508 : ¬ v 508 := u3x0 h.g29.c2556 (neg2 b62) b36
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b228 : v 228 := u6x5 (d9868 v h) b80 (neg2 b75) b36 b229 b227
  have b65 : ¬ v 65 := u12x11 (d4296 v h) b95 (neg2 b6) (neg2 b3) b252 (neg2 b5) b247 (neg2 b2) (neg2 b18) (neg2 b17) b257 b81
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b374 : ¬ v 374 := u7x0 (d12362 v h) b1 b475 b7 b540 b476 (neg2 b84)
  have b39 : v 39 := u2x1 h.g12.c1108 (neg2 b228)
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b13 : ¬ v 13 := u4x1 h.g1.c96 (neg2 b2) (neg2 b34) (neg2 b39)
  exact u5x5 (d10302 v h) b13 (neg2 b381) b374 b375 b373

theorem d12891 (v : Nat → Prop) (h : Inputs v) : ¬ v 374 ∨ v 477 ∨ v 444 ∨ v 36 ∨ ¬ v 34 ∨ v 509 ∨ v 476 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b93 : ¬ v 93 := u5x0 (d12876 v h) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b207 : ¬ v 207 := u5x0 (d4297 v h) (neg2 b2) (neg2 b18) (neg2 b84) (neg2 b86)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b258 : ¬ v 258 := u2x0 h.g14.c1230 b95
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b33 : ¬ v 33 := u4x2 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b34)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b443 : ¬ v 443 := u4x3 h.g40.c3600 (neg2 b69) (neg2 b172) (neg2 b374)
  have b475 : ¬ v 475 := u11x0 (d12879 v h) b443 (neg2 b94) b444 b340 b292 (neg2 b3) b19 (neg2 b6) (neg2 b86) (neg2 b60)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b614 : ¬ v 614 := u3x0 h.g39.c3456 (neg2 b341) b36
  have b508 : v 508 := u5x3 (d10124 v h) b36 (neg2 b341) b509 b507
  have b612 : v 612 := u5x3 (d10274 v h) (neg2 b275) b33 b614 (neg2 b102)
  exact u7x7 (d12527 v h) (neg2 b612) (neg2 b508) (neg2 b34) b248 (neg2 b2) b258 (neg2 b18)

theorem d12892 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ ¬ v 34 ∨ v 509 ∨ v 7 ∨ v 476 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b93 : ¬ v 93 := u5x0 (d12876 v h) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b1 : ¬ v 1 := u3x2 (d11147 v h) b173 (neg2 b69)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b88 : ¬ v 88 := u5x0 (d5685 v h) (neg2 b137) (neg2 b172) (neg2 b5) (neg2 b2)
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b87 : ¬ v 87 := u5x0 (d6976 v h) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b18)
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b36 : ¬ v 36 := u9x0 (d12887 v h) (neg2 b34) b509 b7 b476 (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u5x0 (d4297 v h) (neg2 b2) (neg2 b18) (neg2 b84) (neg2 b86)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b378 : v 378 := u21x0 (d12890 v h) b95 b36 (neg2 b34) b509 b7 b476 b227 (neg2 b3) b252 (neg2 b17) b257 (neg2 b6) b373 (neg2 b5) (neg2 b2) b1 (neg2 b18) b229 (neg2 b75) (neg2 b84)
  have b444 : ¬ v 444 := u15x0 (d12888 v h) b36 (neg2 b34) b7 b227 (neg2 b3) b252 (neg2 b6) b373 (neg2 b2) (neg2 b172) (neg2 b18) b229 (neg2 b75) (neg2 b69)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b374 : ¬ v 374 := u11x0 (d12891 v h) b477 b444 b36 (neg2 b34) b509 b476 (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b375 : v 375 := u5x3 (d10305 v h) b7 (neg2 b378) b374 b373
  have b341 : ¬ v 341 := u3x1 h.g23.c2067 (neg2 b375) b7
  have b443 : ¬ v 443 := u4x3 h.g40.c3601 (neg2 b69) (neg2 b172) (neg2 b375)
  have b475 : v 475 := u4x3 (d10359 v h) b341 b477 b476
  exact u11x11 (d12879 v h) (neg2 b475) b443 (neg2 b94) b444 b340 b292 (neg2 b3) b19 (neg2 b6) (neg2 b86) (neg2 b60)

theorem d12893 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 509 ∨ v 7 ∨ v 476 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b93 : ¬ v 93 := u5x0 (d12876 v h) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b87 : ¬ v 87 := u5x0 (d6976 v h) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b18)
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b88 : ¬ v 88 := u5x0 (d5685 v h) (neg2 b137) (neg2 b172) (neg2 b5) (neg2 b2)
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b207 : ¬ v 207 := u5x0 (d4297 v h) (neg2 b2) (neg2 b18) (neg2 b84) (neg2 b86)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b1 : ¬ v 1 := u3x2 (d11147 v h) b173 (neg2 b69)
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b36 : ¬ v 36 := u9x0 (d12887 v h) (neg2 b34) b509 b7 b476 (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b378 : v 378 := u21x0 (d12890 v h) b95 b36 (neg2 b34) b509 b7 b476 b227 (neg2 b3) b252 (neg2 b17) b257 (neg2 b6) b373 (neg2 b5) (neg2 b2) b1 (neg2 b18) b229 (neg2 b75) (neg2 b84)
  have b20 : v 20 := u10x1 (d12889 v h) (neg2 b378) (neg2 b34) b509 b7 b476 (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b477 : v 477 := u9x0 (d12892 v h) (neg2 b34) b509 b7 b476 (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b374 : ¬ v 374 := u3x0 h.g23.c2059 (neg2 b293) b7
  have b546 : v 546 := u6x2 (d10136 v h) b8 (neg2 b293) b544 b543 (neg2 b85)
  have b375 : v 375 := u5x3 (d10305 v h) b7 (neg2 b378) b374 b373
  have b329 : ¬ v 329 := u3x1 h.g31.c2737 (neg2 b546) b4
  have b414 : v 414 := u4x3 (d12480 v h) (neg2 b375) (neg2 b137) (neg2 b69)
  exact u2x2 h.g24.c2190 (neg2 b414) b329

theorem d12894 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 281 ∨ ¬ v 341 ∨ ¬ v 378 ∨ v 544 ∨ v 4 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b546 : ¬ v 546 := u3x0 h.g31.c2739 (neg2 b341) b8
  exact u6x6 (d10140 v h) (neg2 b281) b4 b546 b544 b543 (neg2 b85)

theorem d12895 (v : Nat → Prop) (h : Inputs v) : v 475 ∨ ¬ v 374 ∨ v 477 ∨ v 20 ∨ ¬ v 378 ∨ ¬ v 36 ∨ v 612 ∨ v 508 ∨ v 34 ∨ v 509 ∨ v 7 ∨ v 476 ∨ v 544 ∨ v 4 ∨ v 19 ∨ ¬ v 6 ∨ v 373 ∨ ¬ v 137 ∨ ¬ v 172 ∨ ¬ v 102 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b475 : ¬ v 475 := fun z => rejected (Or.inl z)
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b547 : ¬ v 547 := u3x0 h.g31.c2755 (neg2 b378) b20
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b444 : ¬ v 444 := u6x0 (d12653 v h) b373 (neg2 b172) (neg2 b378) b7 (neg2 b69)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b548 : v 548 := u9x0 (d6282 v h) b444 b475 (neg2 b86) b547 b443 b20 b476 b19
  have b445 : v 445 := u5x2 (d10346 v h) (neg2 b341) b20 b443 b444
  have b61 : ¬ v 61 := u3x1 h.g32.c2763 (neg2 b548) b19
  have b414 : ¬ v 414 := u4x2 h.g41.c3724 (neg2 b137) (neg2 b172) (neg2 b445)
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b413 : v 413 := u5x1 (d10501 v h) b414 (neg2 b374) (neg2 b69) (neg2 b137)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b614 : v 614 := u5x2 (d10278 v h) (neg2 b281) b34 b612 (neg2 b102)
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b32 : v 32 := u5x0 (d10363 v h) (neg2 b365) b477 b476 b475
  have b8 : v 8 := u7x0 (d12894 v h) (neg2 b281) (neg2 b341) (neg2 b378) b544 b4 (neg2 b85)
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b40 : v 40 := u8x2 (d4989 v h) (neg2 b102) b35 b612 b508 b443 (neg2 b377) b444
  have b507 : ¬ v 507 := u3x0 h.g29.c2546 (neg2 b377) b35
  have b37 : v 37 := u11x4 (d12208 v h) b373 (neg2 b378) b7 (neg2 b137) b33 b612 b508 b34 (neg2 b102) (neg2 b69)
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b29 : ¬ v 29 := u4x0 h.g5.c445 (neg2 b32) (neg2 b37) (neg2 b40)
  exact u5x5 (d10362 v h) (neg2 b347) b29 b477 b476 b475

theorem d12896 (v : Nat → Prop) (h : Inputs v) : ¬ v 374 ∨ v 477 ∨ v 20 ∨ ¬ v 378 ∨ ¬ v 36 ∨ v 509 ∨ v 7 ∨ v 476 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b547 : ¬ v 547 := u3x0 h.g31.c2755 (neg2 b378) b20
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b93 : ¬ v 93 := u5x0 (d12876 v h) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b444 : ¬ v 444 := u6x0 (d12653 v h) b373 (neg2 b172) (neg2 b378) b7 (neg2 b69)
  have b34 : ¬ v 34 := u8x0 (d12893 v h) b509 b7 b476 (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b88 : ¬ v 88 := u5x0 (d5685 v h) (neg2 b137) (neg2 b172) (neg2 b5) (neg2 b2)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b475 : v 475 := u21x0 (d12895 v h) (neg2 b374) b477 b20 (neg2 b378) (neg2 b36) b612 b508 b34 b509 b7 b476 b544 b4 b19 (neg2 b6) b373 (neg2 b137) (neg2 b172) (neg2 b102) (neg2 b69)
  have b25 : v 25 := u2x0 (d8420 v h) (neg2 b475)
  have b81 : ¬ v 81 := u2x1 h.g27.c2415 (neg2 b475)
  have b27 : ¬ v 27 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b25)
  have b377 : ¬ v 377 := u3x1 h.g27.c2420 (neg2 b475) b27
  have b8 : ¬ v 8 := u9x1 (d9547 v h) b20 (neg2 b5) (neg2 b6) (neg2 b18) b27 (neg2 b2) (neg2 b3) (neg2 b36)
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b548 : ¬ v 548 := u3x0 h.g32.c2763 (neg2 b61) b19
  have b414 : ¬ v 414 := u16x0 (d11795 v h) b544 b612 (neg2 b102) b443 b548 b543 b547 b444 b34 b4 (neg2 b3) (neg2 b17) (neg2 b137) b19 (neg2 b172)
  have b413 : v 413 := u5x1 (d10501 v h) b414 (neg2 b374) (neg2 b69) (neg2 b137)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b614 : v 614 := u5x2 (d10278 v h) (neg2 b281) b34 b612 (neg2 b102)
  have b285 : v 285 := u6x1 (d12178 v h) (neg2 b281) b286 (neg2 b137) (neg2 b60) (neg2 b69)
  have b546 : v 546 := u6x2 (d10140 v h) (neg2 b281) b4 b544 b543 (neg2 b85)
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b95 : ¬ v 95 := u3x1 h.g15.c1369 (neg2 b285) b34
  have b16 : v 16 := u3x2 h.g31.c2742 (neg2 b546) (neg2 b365)
  have b258 : ¬ v 258 := u2x0 h.g14.c1230 b95
  have b24 : ¬ v 24 := u4x3 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b17)
  have b259 : v 259 := u13x4 (d12510 v h) b81 (neg2 b3) (neg2 b6) (neg2 b5) b88 (neg2 b17) b95 (neg2 b2) b258 (neg2 b18) (neg2 b60) b247
  exact u2x2 h.g14.c1235 (neg2 b259) b24

theorem d12897 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ v 20 ∨ ¬ v 378 ∨ ¬ v 36 ∨ v 509 ∨ v 7 ∨ v 476 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b93 : ¬ v 93 := u5x0 (d12876 v h) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b444 : ¬ v 444 := u6x0 (d12653 v h) b373 (neg2 b172) (neg2 b378) b7 (neg2 b69)
  have b34 : ¬ v 34 := u8x0 (d12893 v h) b509 b7 b476 (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b374 : ¬ v 374 := u12x0 (d12896 v h) b477 b20 (neg2 b378) (neg2 b36) b509 b7 b476 (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b375 : v 375 := u5x3 (d10305 v h) b7 (neg2 b378) b374 b373
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b341 : ¬ v 341 := u3x1 h.g23.c2067 (neg2 b375) b7
  have b33 : v 33 := u4x1 (d10463 v h) (neg2 b323) b509 b508
  have b475 : v 475 := u4x3 (d10359 v h) b341 b477 b476
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  exact u15x15 (d12883 v h) (neg2 b475) b443 b444 b20 b340 b292 b7 (neg2 b3) b19 (neg2 b6) (neg2 b86) (neg2 b2) (neg2 b18) (neg2 b60) b212

theorem d12898 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 378 ∨ ¬ v 36 ∨ v 509 ∨ v 7 ∨ v 476 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b93 : ¬ v 93 := u5x0 (d12876 v h) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b444 : ¬ v 444 := u6x0 (d12653 v h) b373 (neg2 b172) (neg2 b378) b7 (neg2 b69)
  have b34 : ¬ v 34 := u8x0 (d12893 v h) b509 b7 b476 (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b547 : ¬ v 547 := u3x0 h.g31.c2755 (neg2 b378) b20
  have b477 : v 477 := u11x0 (d12897 v h) b20 (neg2 b378) (neg2 b36) b509 b7 b476 (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b374 : ¬ v 374 := u3x0 h.g23.c2059 (neg2 b293) b7
  have b548 : v 548 := u8x3 (d5860 v h) (neg2 b293) b20 (neg2 b86) b444 b547 b443 b19
  have b394 : v 394 := u5x3 (d9718 v h) b59 (neg2 b378) b393 b7
  have b375 : v 375 := u5x3 (d10305 v h) b7 (neg2 b378) b374 b373
  have b61 : ¬ v 61 := u3x1 h.g32.c2763 (neg2 b548) b19
  have b323 : v 323 := u2x1 h.g23.c2101 (neg2 b394)
  have b414 : v 414 := u4x3 (d12480 v h) (neg2 b375) (neg2 b137) (neg2 b69)
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b33 : v 33 := u4x1 (d10463 v h) (neg2 b323) b509 b508
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b507 : v 507 := u5x4 (d10126 v h) b34 (neg2 b329) b509 b508
  exact u3x3 h.g29.c2546 (neg2 b507) (neg2 b377) b35

theorem d12899 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ ¬ v 36 ∨ v 509 ∨ v 7 ∨ v 476 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b34 : ¬ v 34 := u8x0 (d12893 v h) b509 b7 b476 (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b93 : ¬ v 93 := u5x0 (d12876 v h) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b20 : v 20 := u10x0 (d12898 v h) (neg2 b378) (neg2 b36) b509 b7 b476 (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b33 : ¬ v 33 := u4x2 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b36)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b614 : ¬ v 614 := u13x4 (d12215 v h) b59 (neg2 b347) (neg2 b137) b414 b543 b544 b4 (neg2 b378) b7 b33 b508 (neg2 b69)
  have b374 : v 374 := u5x2 (d10305 v h) b7 (neg2 b378) b375 b373
  have b275 : ¬ v 275 := u5x0 (d10274 v h) b33 b614 b612 (neg2 b102)
  exact u2x2 h.g23.c2056 (neg2 b374) b275

theorem d12900 (v : Nat → Prop) (h : Inputs v) : v 443 ∨ ¬ v 305 ∨ v 375 ∨ ¬ v 341 ∨ v 444 ∨ v 20 ∨ v 374 ∨ v 475 ∨ ¬ v 62 ∨ v 476 ∨ v 19 ∨ v 373 ∨ ¬ v 86 ∨ ¬ v 2 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b443 : ¬ v 443 := fun z => rejected (Or.inl z)
  have b305 : v 305 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b547 : v 547 := u8x6 (d9525 v h) b20 (neg2 b86) (neg2 b62) b476 b443 b19 b475
  have b445 : v 445 := u5x2 (d10346 v h) (neg2 b341) b20 b443 b444
  have b380 : v 380 := u2x1 h.g31.c2744 (neg2 b547)
  have b22 : v 22 := u3x2 h.g26.c2313 (neg2 b445) (neg2 b305)
  have b11 : v 11 := u5x0 (d10303 v h) (neg2 b380) b374 b375 b373
  exact u4x4 h.g0.c39 (neg2 b2) (neg2 b11) (neg2 b18) (neg2 b22)

theorem d12901 (v : Nat → Prop) (h : Inputs v) : ¬ v 341 ∨ v 20 ∨ v 374 ∨ v 475 ∨ v 80 ∨ ¬ v 62 ∨ v 7 ∨ v 476 ∨ ¬ v 6 ∨ v 539 ∨ v 373 ∨ ¬ v 2 ∨ ¬ v 137 ∨ ¬ v 172 ∨ ¬ v 18 ∨ ¬ v 73 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b444 : ¬ v 444 := u6x0 (d12877 v h) b20 b7 b373 (neg2 b172) (neg2 b69)
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b375 : ¬ v 375 := u3x0 h.g23.c2067 (neg2 b341) b7
  have b542 : ¬ v 542 := u3x0 h.g31.c2698 (neg2 b341) b7
  have b305 : v 305 := u5x0 (d10127 v h) b542 b540 b539 (neg2 b84)
  have b443 : v 443 := u15x0 (d12900 v h) (neg2 b305) b375 (neg2 b341) b444 b20 b374 b475 (neg2 b62) b476 b19 b373 (neg2 b86) (neg2 b2) (neg2 b18)
  have b413 : ¬ v 413 := u4x2 h.g41.c3720 (neg2 b137) (neg2 b172) (neg2 b443)
  have b21 : v 21 := u11x1 (d11718 v h) (neg2 b443) (neg2 b3) (neg2 b6) (neg2 b2) (neg2 b18) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b172) (neg2 b73)
  have b411 : v 411 := u5x1 (d10503 v h) b413 (neg2 b443) (neg2 b137) (neg2 b172)
  have b376 : v 376 := u2x1 h.g24.c2158 (neg2 b411)
  have b381 : ¬ v 381 := u7x0 (d11622 v h) (neg2 b376) b373 b374 b375 (neg2 b443) (neg2 b2)
  have b24 : ¬ v 24 := u4x2 (d10459 v h) b381 (neg2 b21) (neg2 b172)
  have b13 : v 13 := u9x3 (d11632 v h) b374 b375 b381 (neg2 b443) (neg2 b69) (neg2 b137) (neg2 b17) (neg2 b18)
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  have b223 : v 223 := u6x3 (d9864 v h) b80 (neg2 b73) b224 b20 b222
  exact u2x2 h.g12.c1094 (neg2 b223) b23

theorem d12902 (v : Nat → Prop) (h : Inputs v) : v 443 ∨ v 375 ∨ ¬ v 353 ∨ v 445 ∨ v 444 ∨ v 20 ∨ v 374 ∨ v 475 ∨ ¬ v 62 ∨ v 476 ∨ v 19 ∨ v 373 ∨ ¬ v 86 ∨ ¬ v 2 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b443 : ¬ v 443 := fun z => rejected (Or.inl z)
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inl z))
  have b353 : v 353 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b445 : ¬ v 445 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b547 : v 547 := u8x6 (d9525 v h) b20 (neg2 b86) (neg2 b62) b476 b443 b19 b475
  have b22 : v 22 := u5x0 (d10347 v h) (neg2 b353) b445 b443 b444
  have b380 : v 380 := u2x1 h.g31.c2744 (neg2 b547)
  have b11 : ¬ v 11 := u4x1 h.g0.c39 (neg2 b2) (neg2 b18) (neg2 b22)
  exact u5x5 (d10303 v h) b11 (neg2 b380) b374 b375 b373

theorem d12903 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 378 ∨ v 508 ∨ v 509 ∨ v 7 ∨ v 476 ∨ ¬ v 6 ∨ v 373 ∨ ¬ v 2 ∨ ¬ v 137 ∨ v 1 ∨ ¬ v 172 ∨ ¬ v 18 ∨ ¬ v 73 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b475 : ¬ v 475 := u2x0 h.g27.c2410 b378
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b374 : ¬ v 374 := u7x0 (d12362 v h) b1 b475 b7 b540 b476 (neg2 b84)
  have b80 : ¬ v 80 := u2x1 h.g27.c2405 b378
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b444 : ¬ v 444 := u6x0 (d12877 v h) b20 b7 b373 (neg2 b172) (neg2 b69)
  have b341 : ¬ v 341 := u17x0 (d12901 v h) b20 b374 b475 b80 (neg2 b62) b7 b476 (neg2 b6) b539 b373 (neg2 b2) (neg2 b137) (neg2 b172) (neg2 b18) (neg2 b73) (neg2 b69)
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b542 : v 542 := u6x2 (d10128 v h) b7 (neg2 b293) b540 b539 (neg2 b84)
  have b353 : v 353 := u2x1 h.g31.c2694 (neg2 b542)
  have b323 : ¬ v 323 := u3x1 h.g31.c2695 (neg2 b542) b1
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b443 : v 443 := u15x0 (d12902 v h) b375 (neg2 b353) b445 b444 b20 b374 b475 (neg2 b62) b476 b19 b373 (neg2 b86) (neg2 b2) (neg2 b18)
  have b413 : ¬ v 413 := u4x2 h.g41.c3720 (neg2 b137) (neg2 b172) (neg2 b443)
  have b21 : v 21 := u11x1 (d11718 v h) (neg2 b443) (neg2 b3) (neg2 b6) (neg2 b2) (neg2 b18) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b172) (neg2 b73)
  have b411 : v 411 := u5x1 (d10503 v h) b413 (neg2 b443) (neg2 b137) (neg2 b172)
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b376 : v 376 := u2x1 h.g24.c2158 (neg2 b411)
  have b347 : ¬ v 347 := u3x1 h.g31.c2699 (neg2 b542) b9
  have b507 : ¬ v 507 := u4x0 (d11452 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  exact u4x4 (d10119 v h) b347 b509 b508 b507

theorem d12905 (v : Nat → Prop) (h : Inputs v) : ¬ v 317 ∨ v 543 ∨ v 546 ∨ v 542 ∨ v 410 ∨ v 544 ∨ ¬ v 6 ∨ ¬ v 85 ∨ ¬ v 5 ∨ v 1 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b317 : v 317 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inl z))
  have b546 : ¬ v 546 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b542 : ¬ v 542 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b410 : ¬ v 410 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b16 : v 16 := u6x1 (d10138 v h) (neg2 b317) b546 b544 b543 (neg2 b85)
  have b15 : v 15 := u7x2 (d11549 v h) (neg2 b317) b410 b1 b542 (neg2 b84) b539
  exact u4x4 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6) (neg2 b16)

theorem d12906 (v : Nat → Prop) (h : Inputs v) : ¬ v 614 ∨ v 477 ∨ v 507 ∨ v 475 ∨ v 508 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inl z))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b29 : v 29 := u5x1 (d10362 v h) (neg2 b347) b477 b476 b475
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b37 : v 37 := u3x2 h.g39.c3457 (neg2 b614) (neg2 b347)
  have b32 : v 32 := u5x0 (d10363 v h) (neg2 b365) b477 b476 b475
  have b40 : v 40 := u5x0 (d10123 v h) (neg2 b365) b509 b508 b507
  exact u4x4 h.g5.c445 (neg2 b29) (neg2 b32) (neg2 b37) (neg2 b40)

theorem d12907 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ v 410 ∨ v 507 ∨ v 8 ∨ v 475 ∨ ¬ v 62 ∨ v 612 ∨ v 508 ∨ v 34 ∨ v 509 ∨ v 7 ∨ v 476 ∨ v 544 ∨ v 4 ∨ ¬ v 6 ∨ ¬ v 85 ∨ ¬ v 5 ∨ v 1 ∨ ¬ v 102 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b410 : ¬ v 410 := fun z => rejected (Or.inr (Or.inl z))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  have b426 : ¬ v 426 := u2x0 h.g25.c2227 b329
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b542 : ¬ v 542 := u3x0 h.g31.c2698 (neg2 b341) b7
  have b546 : ¬ v 546 := u3x0 h.g31.c2739 (neg2 b341) b8
  have b614 : ¬ v 614 := u7x0 (d12906 v h) b477 b507 b475 b508 b509 b476
  have b281 : ¬ v 281 := u5x0 (d10278 v h) b34 b614 b612 (neg2 b102)
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b425 : ¬ v 425 := u2x0 h.g25.c2224 b281
  have b543 : v 543 := u11x1 (d12905 v h) (neg2 b317) b546 b542 b410 b544 (neg2 b6) (neg2 b85) (neg2 b5) b1 (neg2 b84)
  have b376 : v 376 := u5x1 (d9911 v h) (neg2 b62) b8 b426 b425
  exact u3x3 h.g31.c2712 (neg2 b543) (neg2 b376) b4

theorem d12908 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ v 509 ∨ v 7 ∨ v 476 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b34 : ¬ v 34 := u8x0 (d12893 v h) b509 b7 b476 (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b93 : ¬ v 93 := u5x0 (d12876 v h) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b1 : ¬ v 1 := u3x2 (d11147 v h) b173 (neg2 b69)
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b378 : ¬ v 378 := u9x0 (d12899 v h) (neg2 b36) b509 b7 b476 (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b475 : ¬ v 475 := u2x0 h.g27.c2410 b378
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b20 : v 20 := u15x0 (d12903 v h) b378 b508 b509 b7 b476 (neg2 b6) b373 (neg2 b2) (neg2 b137) b1 (neg2 b172) (neg2 b18) (neg2 b73) (neg2 b69)
  have b33 : ¬ v 33 := u4x2 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b36)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b410 : ¬ v 410 := u2x0 h.g24.c2145 b323
  have b426 : ¬ v 426 := u2x0 h.g25.c2227 b329
  have b477 : v 477 := u20x0 (d12907 v h) b410 b507 b8 b475 (neg2 b62) b612 b508 b34 b509 b7 b476 b544 b4 (neg2 b6) (neg2 b85) (neg2 b5) b1 (neg2 b102) (neg2 b84)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b542 : v 542 := u6x2 (d10128 v h) b7 (neg2 b293) b540 b539 (neg2 b84)
  have b376 : v 376 := u5x1 (d9911 v h) (neg2 b62) b8 b426 b425
  have b9 : v 9 := u3x2 h.g31.c2699 (neg2 b542) (neg2 b347)
  have b543 : ¬ v 543 := u3x0 h.g31.c2712 (neg2 b376) b4
  have b10 : ¬ v 10 := u4x3 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6)
  have b546 : v 546 := u6x2 (d10136 v h) b8 (neg2 b293) b544 b543 (neg2 b85)
  exact u3x3 h.g31.c2740 (neg2 b546) (neg2 b347) b10

theorem d12909 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ ¬ v 94 ∨ v 36 ∨ v 286 ∨ v 34 ∨ v 509 ∨ v 7 ∨ v 476 ∨ ¬ v 17 ∨ v 373 ∨ ¬ v 137 ∨ ¬ v 18 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b286 : ¬ v 286 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b507 : ¬ v 507 := u3x0 h.g29.c2547 (neg2 b378) b36
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  have b341 : ¬ v 341 := u5x1 (d10124 v h) b36 b509 b508 b507
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b375 : ¬ v 375 := u4x0 (d12480 v h) (neg2 b137) (neg2 b69) b414
  have b374 : v 374 := u5x2 (d10305 v h) b7 (neg2 b378) b375 b373
  have b293 : ¬ v 293 := u3x1 h.g23.c2059 (neg2 b374) b7
  have b413 : v 413 := u5x1 (d10501 v h) b414 (neg2 b374) (neg2 b69) (neg2 b137)
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b475 : v 475 := u4x3 (d10359 v h) b341 b477 b476
  have b285 : v 285 := u6x1 (d12178 v h) (neg2 b281) b286 (neg2 b137) (neg2 b60) (neg2 b69)
  have b25 : v 25 := u2x0 (d8420 v h) (neg2 b475)
  have b26 : v 26 := u3x2 h.g15.c1368 (neg2 b285) (neg2 b94)
  exact u4x4 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b25) (neg2 b26)

theorem d12910 (v : Nat → Prop) (h : Inputs v) : v 509 ∨ v 7 ∨ v 476 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : ¬ v 509 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b93 : ¬ v 93 := u5x0 (d12876 v h) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b88 : ¬ v 88 := u5x0 (d5685 v h) (neg2 b137) (neg2 b172) (neg2 b5) (neg2 b2)
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b207 : ¬ v 207 := u5x0 (d4297 v h) (neg2 b2) (neg2 b18) (neg2 b84) (neg2 b86)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b72 : v 72 := u2x0 h.g8.c729 (neg2 b60)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b34 : ¬ v 34 := u8x0 (d12893 v h) b509 b7 b476 (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b36 : ¬ v 36 := u8x0 (d12908 v h) b509 b7 b476 (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b258 : ¬ v 258 := u2x0 h.g14.c1230 b95
  have b378 : ¬ v 378 := u14x0 (d12909 v h) (neg2 b94) b36 b286 b34 b509 b7 b476 (neg2 b17) b373 (neg2 b137) (neg2 b18) (neg2 b60) (neg2 b69)
  have b81 : ¬ v 81 := u2x1 h.g27.c2406 b378
  have b259 : v 259 := u13x4 (d12510 v h) b81 (neg2 b3) (neg2 b6) (neg2 b5) b88 (neg2 b17) b95 (neg2 b2) b258 (neg2 b18) (neg2 b60) b247
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b9 : v 9 := u6x4 (d9880 v h) b81 (neg2 b57) b248 b249 b247
  have b10 : v 10 := u6x3 (d9884 v h) b81 (neg2 b72) b254 b252 b253
  exact u4x4 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6) (neg2 b10)

theorem d12911 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 20 ∨ ¬ v 378 ∨ v 7 ∨ v 476 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b547 : ¬ v 547 := u3x0 h.g31.c2755 (neg2 b378) b20
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b93 : ¬ v 93 := u5x0 (d12876 v h) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b444 : ¬ v 444 := u6x0 (d12653 v h) b373 (neg2 b172) (neg2 b378) b7 (neg2 b69)
  have b509 : v 509 := u7x0 (d12910 v h) b7 b476 (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b1 : ¬ v 1 := u3x2 (d11147 v h) b173 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b33 : ¬ v 33 := u4x2 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b34)
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b287 : ¬ v 287 := u3x1 h.g29.c2563 (neg2 b509) b35
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b475 : ¬ v 475 := u15x0 (d12883 v h) b443 b444 b20 b340 b292 b7 (neg2 b3) b19 (neg2 b6) (neg2 b86) (neg2 b2) (neg2 b18) (neg2 b60) b212
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b365 : ¬ v 365 := u10x4 (d12642 v h) b173 b374 b443 (neg2 b378) b7 (neg2 b2) (neg2 b18) (neg2 b75) (neg2 b69)
  have b540 : v 540 := u8x3 (d12363 v h) b1 b475 b7 b373 b476 (neg2 b378) (neg2 b84)
  have b548 : v 548 := u9x0 (d6282 v h) b444 b475 (neg2 b86) b547 b443 b20 b476 b19
  have b341 : ¬ v 341 := u5x0 (d10346 v h) b20 b445 b443 b444
  have b614 : ¬ v 614 := u2x0 h.g39.c3452 b365
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  have b612 : v 612 := u5x1 (d12729 v h) b614 (neg2 b477) (neg2 b509) (neg2 b102)
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b15 : v 15 := u3x2 h.g31.c2685 (neg2 b540) (neg2 b66)
  have b24 : v 24 := u3x2 h.g32.c2767 (neg2 b548) (neg2 b66)
  exact u4x4 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18) (neg2 b24)

theorem d12912 (v : Nat → Prop) (h : Inputs v) : ¬ v 341 ∨ v 413 ∨ v 20 ∨ ¬ v 378 ∨ v 7 ∨ v 373 ∨ ¬ v 137 ∨ ¬ v 172 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b444 : ¬ v 444 := u6x0 (d12653 v h) b373 (neg2 b172) (neg2 b378) b7 (neg2 b69)
  have b375 : ¬ v 375 := u3x0 h.g23.c2067 (neg2 b341) b7
  have b445 : v 445 := u5x2 (d10346 v h) (neg2 b341) b20 b443 b444
  have b374 : v 374 := u5x2 (d10305 v h) b7 (neg2 b378) b375 b373
  have b414 : ¬ v 414 := u4x2 h.g41.c3724 (neg2 b137) (neg2 b172) (neg2 b445)
  exact u5x5 (d10501 v h) b414 b413 (neg2 b374) (neg2 b69) (neg2 b137)

theorem d12913 (v : Nat → Prop) (h : Inputs v) : v 414 ∨ v 413 ∨ ¬ v 378 ∨ v 7 ∨ v 373 ∨ ¬ v 137 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b414 : ¬ v 414 := fun z => rejected (Or.inl z)
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b375 : ¬ v 375 := u4x0 (d12480 v h) (neg2 b137) (neg2 b69) b414
  have b374 : ¬ v 374 := u5x2 (d10501 v h) b414 b413 (neg2 b69) (neg2 b137)
  exact u5x5 (d10305 v h) b7 (neg2 b378) b374 b375 b373

theorem d12914 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 378 ∨ ¬ v 36 ∨ v 7 ∨ v 476 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b509 : v 509 := u7x0 (d12910 v h) b7 b476 (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b93 : ¬ v 93 := u5x0 (d12876 v h) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b88 : ¬ v 88 := u5x0 (d5685 v h) (neg2 b137) (neg2 b172) (neg2 b5) (neg2 b2)
  have b331 : ¬ v 331 := u2x0 h.g19.c1722 (neg2 b60)
  have b330 : ¬ v 330 := u2x0 h.g19.c1708 (neg2 b60)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b34 : ¬ v 34 := u9x0 (d12911 v h) b20 (neg2 b378) b7 b476 (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b281 : ¬ v 281 := u3x1 h.g29.c2562 (neg2 b509) b34
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b341 : ¬ v 341 := u9x0 (d12912 v h) b413 b20 (neg2 b378) b7 b373 (neg2 b137) (neg2 b172) (neg2 b69)
  have b414 : v 414 := u7x0 (d12913 v h) b413 (neg2 b378) b7 b373 (neg2 b137) (neg2 b69)
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b614 : ¬ v 614 := u3x0 h.g39.c3454 (neg2 b329) b34
  have b546 : ¬ v 546 := u3x0 h.g31.c2737 (neg2 b329) b4
  have b333 : v 333 := u7x5 (d10071 v h) b4 (neg2 b85) b334 b331 (neg2 b329) b330
  have b477 : ¬ v 477 := u5x2 (d12729 v h) b614 b612 (neg2 b509) (neg2 b102)
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b95 : ¬ v 95 := u3x1 h.g19.c1741 (neg2 b333) b34
  have b475 : v 475 := u4x3 (d10359 v h) b341 b477 b476
  have b258 : ¬ v 258 := u2x0 h.g14.c1230 b95
  have b25 : v 25 := u2x0 (d8420 v h) (neg2 b475)
  have b81 : ¬ v 81 := u2x1 h.g27.c2415 (neg2 b475)
  have b259 : v 259 := u13x4 (d12510 v h) b81 (neg2 b3) (neg2 b6) (neg2 b5) b88 (neg2 b17) b95 (neg2 b2) b258 (neg2 b18) (neg2 b60) b247
  have b27 : ¬ v 27 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b25)
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b8 : ¬ v 8 := u9x1 (d9547 v h) b20 (neg2 b5) (neg2 b6) (neg2 b18) b27 (neg2 b2) (neg2 b3) (neg2 b36)
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  exact u6x6 (d10138 v h) (neg2 b317) b16 b546 b544 b543 (neg2 b85)

theorem d12915 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ ¬ v 36 ∨ v 7 ∨ v 476 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b509 : v 509 := u7x0 (d12910 v h) b7 b476 (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b93 : ¬ v 93 := u5x0 (d12876 v h) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b331 : ¬ v 331 := u2x0 h.g19.c1722 (neg2 b60)
  have b330 : ¬ v 330 := u2x0 h.g19.c1708 (neg2 b60)
  have b20 : v 20 := u9x0 (d12914 v h) (neg2 b378) (neg2 b36) b7 b476 (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b33 : ¬ v 33 := u4x2 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b36)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b281 : ¬ v 281 := u3x1 h.g29.c2562 (neg2 b509) b34
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b37 : v 37 := u11x4 (d12208 v h) b373 (neg2 b378) b7 (neg2 b137) b33 b612 b508 b34 (neg2 b102) (neg2 b69)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b394 : v 394 := u5x3 (d9718 v h) b59 (neg2 b378) b393 b7
  have b414 : v 414 := u7x0 (d12913 v h) b413 (neg2 b378) b7 b373 (neg2 b137) (neg2 b69)
  have b52 : v 52 := u2x1 h.g23.c2103 (neg2 b394)
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b50 : ¬ v 50 := u4x2 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b52)
  have b49 : ¬ v 49 := u4x2 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b52)
  have b53 : ¬ v 53 := u4x3 h.g6.c551 (neg2 b36) (neg2 b37) (neg2 b52)
  have b333 : v 333 := u7x5 (d10071 v h) b4 (neg2 b85) b334 b331 (neg2 b329) b330
  have b592 : ¬ v 592 := u3x0 h.g36.c3224 (neg2 b60) b50
  have b591 : ¬ v 591 := u2x0 (d8452 v h) b49
  have b97 : v 97 := u2x1 h.g19.c1736 (neg2 b333)
  exact u5x5 (d10237 v h) (neg2 b299) b53 (neg2 b97) b592 b591

theorem d12916 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 378 ∨ v 7 ∨ v 476 ∨ ¬ v 6 ∨ v 373 ∨ ¬ v 2 ∨ ¬ v 137 ∨ v 1 ∨ ¬ v 172 ∨ ¬ v 18 ∨ ¬ v 73 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b475 : ¬ v 475 := u2x0 h.g27.c2410 b378
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b374 : ¬ v 374 := u7x0 (d12362 v h) b1 b475 b7 b540 b476 (neg2 b84)
  have b80 : ¬ v 80 := u2x1 h.g27.c2405 b378
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b444 : ¬ v 444 := u6x0 (d12877 v h) b20 b7 b373 (neg2 b172) (neg2 b69)
  have b341 : ¬ v 341 := u17x0 (d12901 v h) b20 b374 b475 b80 (neg2 b62) b7 b476 (neg2 b6) b539 b373 (neg2 b2) (neg2 b137) (neg2 b172) (neg2 b18) (neg2 b73) (neg2 b69)
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b542 : v 542 := u6x2 (d10128 v h) b7 (neg2 b293) b540 b539 (neg2 b84)
  have b353 : v 353 := u2x1 h.g31.c2694 (neg2 b542)
  have b323 : ¬ v 323 := u3x1 h.g31.c2695 (neg2 b542) b1
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b443 : v 443 := u15x0 (d12902 v h) b375 (neg2 b353) b445 b444 b20 b374 b475 (neg2 b62) b476 b19 b373 (neg2 b86) (neg2 b2) (neg2 b18)
  have b413 : ¬ v 413 := u4x2 h.g41.c3720 (neg2 b137) (neg2 b172) (neg2 b443)
  have b21 : v 21 := u11x1 (d11718 v h) (neg2 b443) (neg2 b3) (neg2 b6) (neg2 b2) (neg2 b18) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b172) (neg2 b73)
  have b411 : v 411 := u5x1 (d10503 v h) b413 (neg2 b443) (neg2 b137) (neg2 b172)
  have b376 : v 376 := u2x1 h.g24.c2158 (neg2 b411)
  have b381 : ¬ v 381 := u7x0 (d11622 v h) (neg2 b376) b373 b374 b375 (neg2 b443) (neg2 b2)
  have b24 : ¬ v 24 := u4x2 (d10459 v h) b381 (neg2 b21) (neg2 b172)
  have b13 : v 13 := u9x3 (d11632 v h) b374 b375 b381 (neg2 b443) (neg2 b69) (neg2 b137) (neg2 b17) (neg2 b18)
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  have b223 : v 223 := u6x3 (d9864 v h) b80 (neg2 b73) b224 b20 b222
  exact u2x2 h.g12.c1094 (neg2 b223) b23

theorem d12917 (v : Nat → Prop) (h : Inputs v) : ¬ v 341 ∨ v 425 ∨ v 8 ∨ ¬ v 62 ∨ ¬ v 299 ∨ v 7 ∨ v 544 ∨ v 4 ∨ ¬ v 6 ∨ ¬ v 85 ∨ v 539 ∨ ¬ v 5 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b425 : ¬ v 425 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b542 : ¬ v 542 := u3x0 h.g31.c2698 (neg2 b341) b7
  have b546 : ¬ v 546 := u3x0 h.g31.c2739 (neg2 b341) b8
  have b376 : v 376 := u5x1 (d9911 v h) (neg2 b62) b8 b426 b425
  have b9 : v 9 := u6x0 (d10133 v h) (neg2 b299) b542 b540 b539 (neg2 b84)
  have b543 : ¬ v 543 := u3x0 h.g31.c2712 (neg2 b376) b4
  have b10 : ¬ v 10 := u4x3 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6)
  exact u6x6 (d10139 v h) b10 (neg2 b299) b546 b544 b543 (neg2 b85)

theorem d12918 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ v 7 ∨ v 476 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b509 : v 509 := u7x0 (d12910 v h) b7 b476 (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b93 : ¬ v 93 := u5x0 (d12876 v h) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b1 : ¬ v 1 := u3x2 (d11147 v h) b173 (neg2 b69)
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b378 : ¬ v 378 := u8x0 (d12915 v h) (neg2 b36) b7 b476 (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b475 : ¬ v 475 := u2x0 h.g27.c2410 b378
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b20 : v 20 := u13x0 (d12916 v h) b378 b7 b476 (neg2 b6) b373 (neg2 b2) (neg2 b137) b1 (neg2 b172) (neg2 b18) (neg2 b73) (neg2 b69)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b281 : ¬ v 281 := u3x1 h.g29.c2562 (neg2 b509) b34
  have b425 : ¬ v 425 := u2x0 h.g25.c2224 b281
  have b341 : ¬ v 341 := u13x0 (d12917 v h) b425 b8 (neg2 b62) (neg2 b299) b7 b544 b4 (neg2 b6) (neg2 b85) b539 (neg2 b5) (neg2 b84)
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b614 : v 614 := u5x0 (d12729 v h) b612 (neg2 b477) (neg2 b509) (neg2 b102)
  have b542 : v 542 := u6x2 (d10128 v h) b7 (neg2 b293) b540 b539 (neg2 b84)
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b329 : ¬ v 329 := u3x1 h.g39.c3454 (neg2 b614) b34
  have b546 : ¬ v 546 := u5x1 (d11724 v h) (neg2 b365) (neg2 b542) (neg2 b5) (neg2 b6)
  have b426 : ¬ v 426 := u2x0 h.g25.c2227 b329
  have b543 : v 543 := u6x4 (d10136 v h) b8 (neg2 b293) b546 b544 (neg2 b85)
  have b376 : v 376 := u5x1 (d9911 v h) (neg2 b62) b8 b426 b425
  exact u3x3 h.g31.c2712 (neg2 b543) (neg2 b376) b4

theorem d12919 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 378 ∨ v 7 ∨ v 476 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b509 : v 509 := u7x0 (d12910 v h) b7 b476 (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b36 : ¬ v 36 := u7x0 (d12918 v h) b7 b476 (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b293 : ¬ v 293 := u3x1 h.g29.c2564 (neg2 b509) b36
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b93 : ¬ v 93 := u5x0 (d12876 v h) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b207 : ¬ v 207 := u5x0 (d4297 v h) (neg2 b2) (neg2 b18) (neg2 b84) (neg2 b86)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b331 : ¬ v 331 := u2x0 h.g19.c1722 (neg2 b60)
  have b330 : ¬ v 330 := u2x0 h.g19.c1708 (neg2 b60)
  have b34 : ¬ v 34 := u9x0 (d12911 v h) b20 (neg2 b378) b7 b476 (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b281 : ¬ v 281 := u3x1 h.g29.c2562 (neg2 b509) b34
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b341 : ¬ v 341 := u9x0 (d12912 v h) b413 b20 (neg2 b378) b7 b373 (neg2 b137) (neg2 b172) (neg2 b69)
  have b414 : v 414 := u7x0 (d12913 v h) b413 (neg2 b378) b7 b373 (neg2 b137) (neg2 b69)
  have b475 : v 475 := u4x3 (d10359 v h) b341 b477 b476
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b25 : v 25 := u2x0 (d8420 v h) (neg2 b475)
  have b333 : v 333 := u7x5 (d10071 v h) b4 (neg2 b85) b334 b331 (neg2 b329) b330
  have b26 : ¬ v 26 := u4x3 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b25)
  exact u3x3 h.g19.c1740 (neg2 b333) (neg2 b94) b26

theorem d12920 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 378 ∨ v 7 ∨ v 476 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b93 : ¬ v 93 := u5x0 (d12876 v h) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b444 : ¬ v 444 := u6x0 (d12653 v h) b373 (neg2 b172) (neg2 b378) b7 (neg2 b69)
  have b509 : v 509 := u7x0 (d12910 v h) b7 b476 (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b36 : ¬ v 36 := u7x0 (d12918 v h) b7 b476 (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b293 : ¬ v 293 := u3x1 h.g29.c2564 (neg2 b509) b36
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b207 : ¬ v 207 := u5x0 (d4297 v h) (neg2 b2) (neg2 b18) (neg2 b84) (neg2 b86)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b33 : ¬ v 33 := u4x2 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b34)
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : v 375 := u5x3 (d10305 v h) b7 (neg2 b378) b374 b373
  have b341 : ¬ v 341 := u3x1 h.g23.c2067 (neg2 b375) b7
  have b443 : ¬ v 443 := u4x3 h.g40.c3601 (neg2 b69) (neg2 b172) (neg2 b375)
  have b475 : v 475 := u4x3 (d10359 v h) b341 b477 b476
  exact u11x11 (d12879 v h) (neg2 b475) b443 (neg2 b94) b444 b340 b292 (neg2 b3) b19 (neg2 b6) (neg2 b86) (neg2 b60)

theorem d12921 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ v 7 ∨ v 476 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b509 : v 509 := u7x0 (d12910 v h) b7 b476 (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b93 : ¬ v 93 := u5x0 (d12876 v h) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b20 : v 20 := u8x0 (d12919 v h) (neg2 b378) b7 b476 (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b34 : ¬ v 34 := u8x0 (d12920 v h) (neg2 b378) b7 b476 (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b281 : ¬ v 281 := u3x1 h.g29.c2562 (neg2 b509) b34
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b414 : v 414 := u7x0 (d12913 v h) b413 (neg2 b378) b7 b373 (neg2 b137) (neg2 b69)
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b614 : ¬ v 614 := u3x0 h.g39.c3454 (neg2 b329) b34
  have b546 : ¬ v 546 := u3x0 h.g31.c2737 (neg2 b329) b4
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b37 : v 37 := u5x0 (d10275 v h) (neg2 b299) b614 b612 (neg2 b102)
  have b10 : v 10 := u6x0 (d10139 v h) (neg2 b299) b546 b544 b543 (neg2 b85)
  have b40 : v 40 := u3x2 h.g29.c2567 (neg2 b509) (neg2 b317)
  have b16 : v 16 := u6x1 (d10138 v h) (neg2 b317) b546 b544 b543 (neg2 b85)
  exact u4x4 h.g3.c249 (neg2 b10) (neg2 b16) (neg2 b37) (neg2 b40)

theorem d12922 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 476 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b93 : ¬ v 93 := u5x0 (d12876 v h) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b207 : ¬ v 207 := u5x0 (d4297 v h) (neg2 b2) (neg2 b18) (neg2 b84) (neg2 b86)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b1 : ¬ v 1 := u3x2 (d11147 v h) b173 (neg2 b69)
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b88 : ¬ v 88 := u5x0 (d5685 v h) (neg2 b137) (neg2 b172) (neg2 b5) (neg2 b2)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b509 : v 509 := u7x0 (d12910 v h) b7 b476 (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b36 : ¬ v 36 := u7x0 (d12918 v h) b7 b476 (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b293 : ¬ v 293 := u3x1 h.g29.c2564 (neg2 b509) b36
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b258 : ¬ v 258 := u2x0 h.g14.c1230 b95
  have b378 : ¬ v 378 := u7x0 (d12921 v h) b7 b476 (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b81 : ¬ v 81 := u2x1 h.g27.c2406 b378
  have b475 : ¬ v 475 := u2x0 h.g27.c2410 b378
  have b612 : ¬ v 612 := u3x0 h.g39.c3440 (neg2 b62) b36
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b259 : v 259 := u13x4 (d12510 v h) b81 (neg2 b3) (neg2 b6) (neg2 b5) b88 (neg2 b17) b95 (neg2 b2) b258 (neg2 b18) (neg2 b60) b247
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b614 : ¬ v 614 := u3x0 h.g39.c3456 (neg2 b341) b36
  have b542 : ¬ v 542 := u3x0 h.g31.c2698 (neg2 b341) b7
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  exact u6x6 (d10134 v h) b15 (neg2 b317) b542 b540 b539 (neg2 b84)

theorem d12923 (v : Nat → Prop) (h : Inputs v) : ¬ v 341 ∨ v 258 ∨ v 248 ∨ v 35 ∨ v 36 ∨ ¬ v 34 ∨ v 509 ∨ ¬ v 378 ∨ v 20 ∨ ¬ v 2 ∨ ¬ v 18 ∨ ¬ v 102 := by
  apply Classical.byContradiction
  intro rejected
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b258 : ¬ v 258 := fun z => rejected (Or.inr (Or.inl z))
  have b248 : ¬ v 248 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b507 : ¬ v 507 := u3x0 h.g29.c2547 (neg2 b378) b36
  have b458 : ¬ v 458 := u2x0 h.g27.c2354 (neg2 b341)
  have b614 : ¬ v 614 := u3x0 h.g39.c3456 (neg2 b341) b36
  have b508 : v 508 := u5x3 (d10124 v h) b36 (neg2 b341) b509 b507
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b612 : ¬ v 612 := u7x0 (d12527 v h) (neg2 b508) (neg2 b34) b248 (neg2 b2) b258 (neg2 b18)
  have b457 : v 457 := u5x3 (d9932 v h) b61 (neg2 b378) b20 b458
  have b287 : ¬ v 287 := u5x1 (d10273 v h) b35 b614 b612 (neg2 b102)
  exact u2x2 h.g26.c2350 (neg2 b457) b287

theorem d12924 (v : Nat → Prop) (h : Inputs v) : ¬ v 475 ∨ v 340 ∨ v 292 ∨ v 95 ∨ v 36 ∨ ¬ v 34 ∨ v 443 ∨ v 227 ∨ ¬ v 3 ∨ v 252 ∨ ¬ v 6 ∨ v 373 ∨ ¬ v 2 ∨ ¬ v 172 ∨ ¬ v 18 ∨ v 229 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b475 : v 475 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inl z))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b227 : ¬ v 227 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b207 : ¬ v 207 := u5x0 (d4297 v h) (neg2 b2) (neg2 b18) (neg2 b84) (neg2 b86)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b80 : ¬ v 80 := u2x1 h.g27.c2414 (neg2 b475)
  have b81 : ¬ v 81 := u2x1 h.g27.c2415 (neg2 b475)
  have b444 : v 444 := u11x3 (d12879 v h) (neg2 b475) b443 (neg2 b94) b340 b292 (neg2 b3) b19 (neg2 b6) (neg2 b86) (neg2 b60)
  have b228 : v 228 := u6x5 (d9868 v h) b80 (neg2 b75) b36 b229 b227
  have b65 : ¬ v 65 := u12x11 (d4296 v h) b95 (neg2 b6) (neg2 b3) b252 (neg2 b5) b247 (neg2 b2) (neg2 b18) (neg2 b17) b257 b81
  have b375 : ¬ v 375 := u4x2 h.g40.c3603 (neg2 b69) (neg2 b172) (neg2 b444)
  have b374 : ¬ v 374 := u4x2 h.g40.c3602 (neg2 b69) (neg2 b172) (neg2 b444)
  have b39 : v 39 := u2x1 h.g12.c1108 (neg2 b228)
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  have b13 : ¬ v 13 := u4x1 h.g1.c96 (neg2 b2) (neg2 b34) (neg2 b39)
  exact u5x5 (d10302 v h) b13 (neg2 b381) b374 b375 b373

theorem d12925 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 509 ∨ ¬ v 378 ∨ v 476 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 60 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b93 : ¬ v 93 := u5x0 (d12876 v h) (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b7 : v 7 := u6x0 (d12922 v h) b476 (neg2 b18) (neg2 b102) (neg2 b60) (neg2 b69)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b87 : ¬ v 87 := u5x0 (d6976 v h) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b18)
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b88 : ¬ v 88 := u5x0 (d5685 v h) (neg2 b137) (neg2 b172) (neg2 b5) (neg2 b2)
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b36 : ¬ v 36 := u4x3 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b34)
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b95 : ¬ v 95 := u5x3 (d11656 v h) b36 b20 (neg2 b75) b206
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b258 : ¬ v 258 := u2x0 h.g14.c1230 b95
  have b341 : ¬ v 341 := u12x0 (d12923 v h) b258 b248 b35 b36 (neg2 b34) b509 (neg2 b378) b20 (neg2 b2) (neg2 b18) (neg2 b102)
  have b475 : ¬ v 475 := u18x0 (d12924 v h) b340 b292 b95 b36 (neg2 b34) b443 b227 (neg2 b3) b252 (neg2 b6) b373 (neg2 b2) (neg2 b172) (neg2 b18) b229 (neg2 b60) (neg2 b69)
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b546 : v 546 := u6x2 (d10136 v h) b8 (neg2 b293) b544 b543 (neg2 b85)
  have b329 : ¬ v 329 := u3x1 h.g31.c2737 (neg2 b546) b4
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b375 : ¬ v 375 := u4x0 (d12480 v h) (neg2 b137) (neg2 b69) b414
  have b374 : ¬ v 374 := u5x2 (d10501 v h) b414 b413 (neg2 b69) (neg2 b137)
  have b81 : ¬ v 81 := u4x0 (d10300 v h) b374 b375 b373
  have b80 : ¬ v 80 := u4x0 (d10295 v h) b374 b375 b373
  have b65 : ¬ v 65 := u12x11 (d4296 v h) b95 (neg2 b6) (neg2 b3) b252 (neg2 b5) b247 (neg2 b2) (neg2 b18) (neg2 b17) b257 b81
  have b228 : v 228 := u6x5 (d9868 v h) b80 (neg2 b75) b36 b229 b227
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  have b39 : v 39 := u2x1 h.g12.c1108 (neg2 b228)
  have b13 : v 13 := u5x0 (d10302 v h) (neg2 b381) b374 b375 b373
  exact u4x4 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b34) (neg2 b39)

theorem d12926 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ ¬ v 305 ∨ v 413 ∨ v 414 ∨ ¬ v 341 ∨ v 411 ∨ v 443 ∨ v 20 ∨ ¬ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b305 : v 305 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b12 : v 12 := u5x1 (d10419 v h) (neg2 b64) b414 b413 b411
  have b22 : ¬ v 22 := u4x3 h.g2.c173 (neg2 b3) (neg2 b12) (neg2 b17)
  have b444 : ¬ v 444 := u3x0 h.g26.c2305 (neg2 b64) b22
  have b445 : ¬ v 445 := u3x0 h.g26.c2313 (neg2 b305) b22
  exact u5x5 (d10346 v h) (neg2 b341) b20 b445 b443 b444

theorem d12927 (v : Nat → Prop) (h : Inputs v) : v 475 ∨ v 477 ∨ v 612 ∨ v 508 ∨ v 509 ∨ ¬ v 378 ∨ v 8 ∨ v 20 ∨ ¬ v 7 ∨ v 476 ∨ v 544 ∨ v 4 ∨ v 373 ∨ ¬ v 86 ∨ ¬ v 137 ∨ ¬ v 102 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b475 : ¬ v 475 := fun z => rejected (Or.inl z)
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inl z))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b547 : ¬ v 547 := u3x0 h.g31.c2755 (neg2 b378) b20
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b550 : ¬ v 550 := u3x0 h.g32.c2780 (neg2 b341) b20
  have b281 : ¬ v 281 := u7x1 (d12894 v h) b8 (neg2 b341) (neg2 b378) b544 b4 (neg2 b85)
  have b546 : ¬ v 546 := u3x0 h.g31.c2739 (neg2 b341) b8
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b305 : v 305 := u5x0 (d10135 v h) b546 b544 b543 (neg2 b85)
  have b375 : ¬ v 375 := u4x0 (d12480 v h) (neg2 b137) (neg2 b69) b414
  have b374 : ¬ v 374 := u5x2 (d10501 v h) b414 b413 (neg2 b69) (neg2 b137)
  have b64 : ¬ v 64 := u10x0 (d12926 v h) (neg2 b305) b413 b414 (neg2 b341) b411 b443 b20 (neg2 b3) (neg2 b17)
  have b380 : v 380 := u2x0 h.g30.c2653 b64
  have b548 : ¬ v 548 := u2x0 h.g32.c2759 b64
  have b11 : v 11 := u5x0 (d10303 v h) (neg2 b380) b374 b375 b373
  have b317 : ¬ v 317 := u11x0 (d11753 v h) b544 b546 b547 b543 b550 b548 (neg2 b3) (neg2 b85) (neg2 b17) (neg2 b86)
  have b614 : v 614 := u4x1 (d10271 v h) b317 b612 (neg2 b102)
  have b36 : v 36 := u3x2 h.g39.c3456 (neg2 b614) (neg2 b341)
  have b507 : v 507 := u7x2 (d12906 v h) (neg2 b614) b477 b475 b508 b509 b476
  have b38 : ¬ v 38 := u4x3 h.g1.c104 (neg2 b7) (neg2 b11) (neg2 b36)
  exact u3x3 h.g29.c2548 (neg2 b507) (neg2 b380) b38

theorem d12928 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ v 413 ∨ ¬ v 64 ∨ v 411 ∨ ¬ v 3 ∨ ¬ v 17 ∨ ¬ v 137 ∨ ¬ v 172 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inl z))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b414 : ¬ v 414 := u4x2 h.g41.c3723 (neg2 b137) (neg2 b172) (neg2 b444)
  have b22 : v 22 := u3x2 h.g26.c2305 (neg2 b444) (neg2 b64)
  have b12 : v 12 := u5x1 (d10419 v h) (neg2 b64) b414 b413 b411
  exact u4x4 h.g2.c173 (neg2 b3) (neg2 b12) (neg2 b17) (neg2 b22)

end Cached8101.AsymSevenEight
